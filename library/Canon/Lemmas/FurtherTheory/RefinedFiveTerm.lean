/-
Independence of a flattened combination modulo the lifted five-term relations alone.
-/
import Canon.Lemmas.FiniteTypeFoundations.RefinedBlochInvariant.FlattenedClass

/-!
# The refined combination before the transfer relation

The combination `∑ εⱼ (zⱼ; pⱼ, qⱼ)` of a strong flattening of an idealization of a map of degree one
is determined modulo the lifted five-term relations alone, so before the transfer relation is
divided out.

## Main results

* `FurtherTheory.RefinedFiveTerm.exists_value`: the combination is a value on the chain of lifts.
* `FurtherTheory.RefinedFiveTerm.combination_sub_mem`: two such combinations differ by a sum of
  lifted five-term relations.
-/

noncomputable section

open Set Matrix Topology TopManifold AlgebraicTopology FiniteTypeFoundations.LocalDegree CuspChains
  SingularSubdivision Finsupp DecoratedSimplex StrongFlattening RogersSheets
open scoped MatrixGroups OnePoint

namespace FurtherTheory.RefinedFiveTerm

open Hyperbolic Hyperbolic.CompleteStructure Hyperbolic.CompleteStructure.IsCuspCoordinates
open FlattenedBloch (Flattening fiveTermRelations)

/-- The formal combination `∑ εⱼ (zⱼ; pⱼ, qⱼ)` of signed flattenings. -/
def combination {n : ℕ} (ε : Fin n → ℤ) (F : Fin n → Flattening) : Flattening →₀ ℤ :=
  ∑ t, single (F t) (ε t)

/-- The class of a flattening modulo the lifted five-term relations, zero at `0` and `1`. -/
def classOrZero (z : ℂ) (p q : ℤ) : (Flattening →₀ ℤ) ⧸ fiveTermRelations :=
  if h : z ≠ 0 ∧ z ≠ 1 then QuotientAddGroup.mk' _ (single ⟨⟨z, h⟩, p, q⟩ 1) else 0

/-- It is the class at a flattening. -/
theorem classOrZero_flattening (F : Flattening) :
    classOrZero F.z.1 F.p F.q = QuotientAddGroup.mk' _ (single F 1) := by
  rw [classOrZero, dif_pos F.z.2]

/-- It kills the lifted five-term relations. -/
theorem classOrZero_fiveTerm (x : Fin 5 → ℂ) (p q : Fin 5 → ℤ) (h : IsFiveTerm x p q) :
    ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • classOrZero (x i) (p i) (q i) = 0 := by
  obtain ⟨⟨a, b, ha₀, ha₁, hb₀, hb₁, hab, hx⟩, heq⟩ := h
  have hz : ∀ i, x i ≠ 0 ∧ x i ≠ 1 := fun i => by
    rw [hx]
    have ha' : 1 - a⁻¹ ≠ 0 := sub_ne_zero.2 fun e => ha₁ (inv_eq_one.1 e.symm)
    have hb' : 1 - b⁻¹ ≠ 0 := sub_ne_zero.2 fun e => hb₁ (inv_eq_one.1 e.symm)
    have ha'' : (1 : ℂ) - a ≠ 0 := sub_ne_zero.2 ha₁.symm
    have hb'' : (1 : ℂ) - b ≠ 0 := sub_ne_zero.2 hb₁.symm
    fin_cases i <;>
      simp [ha₀, ha₁, hb₀, hb₁, ha', hb', ha'', hb'', div_eq_one_iff_eq, hab, hab.symm]
  let F : Fin 5 → Flattening := fun i => ⟨⟨x i, hz i⟩, p i, q i⟩
  have hF : FlattenedBloch.IsLiftedFiveTerm F := ⟨⟨a, b, ha₀, ha₁, hb₀, hb₁, hab, hx⟩, heq⟩
  rw [Finset.sum_congr rfl fun (i : Fin 5) _ => congrArg ((-1 : ℤ) ^ (i : ℕ) • ·)
    (show classOrZero (x i) (p i) (q i) = _ from classOrZero_flattening (F i))]
  simp only [← map_zsmul, ← map_sum]
  exact (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure ⟨F, hF, rfl⟩)

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ} {m l : Fin k → S.Γ}
  {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ}

/-- **The combination is a value on the chain of the lifts.** One linear map into the free group
modulo the lifted five-term relations, killing the chains in the ends and the boundaries, gives
the class of the combination of every strong flattening of the shapes of an idealization of a
continuous map. -/
theorem exists_value (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b) :
    letI := cuspAction hΓ
    ∃ W : SChain X 3 →ₗ[ℤ] ((Flattening →₀ ℤ) ⧸ fiveTermRelations),
      (∀ e : SChain X 3, (∀ τ ∈ e.support, range τ ⊆ (h.ballSystem hΓ).ends (projMap S)) →
        W e = 0) ∧
      (∀ c : SChain X 4, W (sbdry X 3 c) = 0) ∧
      ∀ (K : OrderedGluing) (φ : K.Space → CuspCompactification S.Γ) (hφ : Continuous φ)
        (D : IdealizationData S.Γ K φ) (ε : Fin K.numTet → ℤ), K.IsOrientation ε →
        ∀ F : Fin K.numTet → Flattening, (∀ t, (F t).z = D.shape t) →
          FlattenedBloch.IsStrongFlattening K ε F →
        QuotientAddGroup.mk' fiveTermRelations (combination ε F) =
          W ((h.ballSystem hΓ).project (projMap S) 3
            ((h.ballSystem hΓ).toRelative 3
              (∑ t, single (h.hatLift hΓ hφ D t) (ε t)))) ∧
          mapDomain (Quotient.mk'' : C(Splx 2, (h.ballSystem hΓ).Hat) →
              MulAction.orbitRel.Quotient S.Γ C(Splx 2, (h.ballSystem hΓ).Hat))
            (sbdry (h.ballSystem hΓ).Hat 2
              (∑ t, single (h.hatLift hΓ hφ D t) (ε t))) = 0 := by
  let _ := cuspAction hΓ
  obtain ⟨v, hv, hvp⟩ := h.exists_vectors hΓ
  obtain ⟨W, hWe, hWb, hW⟩ := (h.ballSystem hΓ).exists_cycle_value (projMap S)
    (fun γ x hx => Subtype.ext (S.free γ.1 γ.2 x hx)) S.proj_isCoveringMap S.proj_surj
    (fun x y => S.proj_eq_iff_exists_mem.trans
      ⟨fun ⟨γ, hγ, e⟩ => ⟨⟨γ, hγ⟩, e⟩, fun ⟨γ, e⟩ => ⟨γ.1, γ.2, e⟩⟩)
    (lift hΓ) v hv classOrZero classOrZero_fiveTerm
  refine ⟨W, hWe, hWb, fun K φ hφ D ε hε F hF hstr => ?_⟩
  obtain ⟨V, hVp, hVc, hne, hVg⟩ := h.exists_vertexVectors hΓ v hv hvp hφ D
  let G : Fin K.numTet → Fin 4 → Fin K.numTet → Fin 4 → SL(2, ℂ) → Prop := fun j i j' i' B =>
    K.partner (j, i) = (j', i') ∧ ∀ n : Fin 3, B • V j (i.succAbove n) = V j' (i'.succAbove n)
  obtain ⟨c, s, hs, hc, hg⟩ :=
    StrongFlattening.exists_potentials_of_isStrongFlattening hε hstr
  obtain ⟨σ, hσv, hσ, hσf⟩ := StrongFlattening.exists_decoration G hne
    (fun j i j' i' B hB => hB.2) (fun t => (F t).z.1)
    (fun t => by rw [hF]; exact ratio_vertexVectors D hVp hne t)
    (fun t => (F t).p) (fun t => (F t).q) c s hs
    (fun j i j' i' B hB n => by simpa only [hB.1] using hc (j, i) n)
    (fun j i j' i' B hB => by simpa only [hB.1] using hg (j, i))
  have hcell : ∀ t, (h.ballSystem hΓ).IsCell v (h.hatLift hΓ hφ D t) (σ t) := fun t =>
    ⟨fun x ⟨e, e', hee, he, he'⟩ => ⟨_, congrArg (h.hatHomeomorph hΓ).symm
      (h.closedLift_eq hΓ hφ D t x (stdSimplex.ne_vertex_of_ne_zero hee he he')).symm⟩,
      fun e p hp => by rw [hσv]; exact hVc t e p hp⟩
  have hglue : ∀ f, ∃ γ : S.Γ,
      γ • (h.hatLift hΓ hφ D f.1).comp (SingularSubdivision.face 2 f.2) =
        (h.hatLift hΓ hφ D (K.partner f).1).comp
          (SingularSubdivision.face 2 (K.partner f).2) ∧
      (lift hΓ).toFun γ • (σ f.1).face f.2 = (σ (K.partner f).1).face (K.partner f).2 := fun f => by
    obtain ⟨γ, hγ, -⟩ := h.exists_smul_face_eq hΓ hφ D f
    exact ⟨γ, hγ, (hσf _ _ _ _ _ ⟨rfl, hVg f γ hγ⟩).symm⟩
  obtain ⟨hval, hcyc⟩ := hW (Fin K.numTet) _ σ ε K.partner hcell K.partner_partner hε.2 hglue
  have hsym : ∀ t, classOrZero (σ t).shape (σ t).flatP (σ t).flatQ =
      QuotientAddGroup.mk' fiveTermRelations (single (F t) 1) := fun t => by
    rw [(hσ t).1, (hσ t).2.1, (hσ t).2.2, classOrZero_flattening]
  simp only [hsym] at hval
  refine ⟨?_, hcyc⟩
  rw [← hval, combination, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← map_zsmul, Finsupp.smul_single_one]

/-- **Two combinations differ by five-term relations.** For strong flattenings of idealizations of
maps of degree one to one oriented manifold, the difference of the combinations is in the group of
lifted five-term relations. -/
theorem combination_sub_mem (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    (D : AdmissibleData S.Γ) {K K' : OrderedGluing} {ε : Fin K.numTet → ℤ}
    {ε' : Fin K'.numTet → ℤ} {φ : C(K.Space, CuspCompactification S.Γ)}
    {φ' : C(K'.Space, CuspCompactification S.Γ)} (hφ : HasDegreeOne K ε φ)
    (hφ' : HasDegreeOne K' ε' φ') (I : IdealizationData S.Γ K φ) (I' : IdealizationData S.Γ K' φ')
    {F : Fin K.numTet → Flattening} {F' : Fin K'.numTet → Flattening}
    (hF : ∀ t, (F t).z = I.shape t) (hF' : ∀ t, (F' t).z = I'.shape t)
    (hs : FlattenedBloch.IsStrongFlattening K ε F)
    (hs' : FlattenedBloch.IsStrongFlattening K' ε' F') :
    combination ε F - combination ε' F' ∈ fiveTermRelations := by
  let _ := cuspAction hΓ
  obtain ⟨s, v, p, hinj, hv, hpe, hp⟩ := D.exists_simplex hΓ h
  obtain ⟨W, hWe, hWb, hW⟩ := exists_value hΓ h
  obtain ⟨hw, hcyc⟩ := hW K φ φ.continuous I ε hφ.isOrientation F hF hs
  obtain ⟨hw', hcyc'⟩ := hW K' φ' φ'.continuous I' ε' hφ'.isOrientation F' hF' hs'
  rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub, sub_eq_zero]
  refine (hw.trans ?_).trans hw'.symm
  refine h.value_eq_of_relativeClass_eq hΓ W hWe hWb _ _ hcyc hcyc' hpe ?_ ?_ ?_
  · intro τ hτ
    rw [h.push_hatLift hΓ φ.continuous I ε, OrderedGluing.sbdry_imageChain hφ.isOrientation] at hτ
    simp at hτ
  · intro τ hτ
    rw [h.push_hatLift hΓ φ'.continuous I' ε',
      OrderedGluing.sbdry_imageChain hφ'.isOrientation] at hτ
    simp at hτ
  · rw [h.push_hatLift hΓ φ.continuous I ε, h.push_hatLift hΓ φ'.continuous I' ε', hp]
    exact (K.localClass_eq_relativeClass_imageChain ε φ _).symm.trans
      ((hφ.localClass_eq s v hinj hv).trans ((hφ'.localClass_eq s v hinj hv).symm.trans
        (K'.localClass_eq_relativeClass_imageChain ε' φ' _)))

end FurtherTheory.RefinedFiveTerm

end
