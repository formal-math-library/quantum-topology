/-
Values of ideal triangulations and of ordered ones.
-/
import Canon.Lemmas.FurtherNotions.UnorderedGluing.FlagClass
import Canon.Lemmas.FurtherNotions.UnorderedGluing.Flags
import Canon.Lemmas.FurtherNotions.UnorderedGluing.OrderedCycle

/-!
# Comparison with ordered triangulations

The flags of the lifts of an ideal triangulation and the lifts of an ordered triangulation are
decorated cycles of opposite classes.  So an alternating function of flattened shapes that satisfies
the five-term relation has opposite sums over the two, however the tetrahedra of the first are
decorated over the equivariant vectors at the cusps.

## Main results

* `FurtherNotions.UnorderedGluing.IsLifted.exists_vectors`: vectors at the vertices, glued at the sides.
* `FurtherNotions.UnorderedGluing.IsLifted.sum_tetValue`: the sums are opposite.
-/

noncomputable section

open Set Topology TopManifold AlgebraicTopology FiniteTypeFoundations
  FiniteTypeFoundations.LocalDegree CuspChains SingularSubdivision Finsupp Hyperbolic
  Hyperbolic.CompleteStructure DecoratedSimplex
  TuraevViro TuraevViro.GluedTetrahedra TuraevViro.IdealDeveloping
open scoped MatrixGroups OnePoint

namespace FurtherNotions.UnorderedGluing

/-- A decorated cycle with its signs reversed. -/
theorem IsDecoratedCycle.neg {G H P : Type*} [Group G] [TopologicalSpace H] [MulAction G H]
    [MulAction G P] [ContinuousConstSMul G H] {B : BallSystem G H P} {ρ : ProjectiveLift G}
    {v : P → SignedVec} {ι : Type} {σ : ι → C(Splx 3, B.Hat)} {D : ι → DecoratedSimplex.Simplex 4}
    {ε : ι → ℤ} (hc : IsDecoratedCycle B ρ v σ D ε) :
    IsDecoratedCycle B ρ v σ D fun j => -ε j :=
  ⟨hc.cell, hc.pair.imp fun _ h => ⟨h.1, fun f => by rw [neg_mul, h.2.1 f, neg_mul], h.2.2⟩⟩

/-- The class of a cycle with its signs reversed. -/
theorem relativeClass_neg {Y : Type} [TopologicalSpace Y] {B : Set Y} {n : ℕ} {z : SChain Y (n + 1)}
    (hz : sbdry Y n z = 0) : relativeClass B (-z) = -relativeClass B z := by
  have h0 : ∀ w : SChain Y (n + 1), sbdry Y n w = 0 →
      ∀ τ ∈ (sbdry Y n w).support, range τ ⊆ B := fun w hw τ hτ => by
    rw [hw] at hτ
    simp at hτ
  refine eq_neg_of_add_eq_zero_left ?_
  rw [← relativeClass_add _ _ (h0 _ (by rw [map_neg, hz, neg_zero])) (h0 _ hz), neg_add_cancel]
  exact (relativeClass_eq_zero_iff _ (h0 _ (map_zero _))).2 ⟨0, 0, by simp, by simp⟩

/-- The shapes from vectors over the points at infinity. -/
theorem ratio_eq_of_point {V : Fin 4 → SignedVec} {q : Fin 4 → OnePoint ℂ}
    (hV : ∀ a, (V a).point = q a) (hne : ∀ a b, a ≠ b → areaSq (V a) (V b) ≠ 0) :
    CrossRatioCocycle.ratio (V 0).rep (V 1).rep (V 3).rep (V 2).rep =
      PreBloch.crossRatio (q 0) (q 1) (q 3) (q 2) := by
  have e := (DecoratedSimplex.Simplex.ofVertices (V ∘ Equiv.swap 2 3) fun i j hij =>
    hne _ _ ((Equiv.swap 2 3).injective.ne hij)).shape_eq_crossRatio
  simp only [DecoratedSimplex.Simplex.shape, DecoratedSimplex.Simplex.ofVertices] at e
  rw [← hV, ← hV, ← hV, ← hV]
  exact e

variable {N : Type*} [TopologicalSpace N] {T : GluedTetrahedra N}
  {hI : ∀ t a, T.ideal t a} {S : CompleteStructure (InteriorSpace T)}
  {str : T.Tet → OpenTruncated → Hyperbolic.UpperHalfSpace} {q : T.Tet → Fin 4 → OnePoint ℂ}
  {k : ℕ} {m l : Fin k → S.Γ} {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ}
  {hΓ : S.IsOriented} {h : S.IsCuspCoordinates m l g a b} {p : T.Tet → Fin 4 → S.Cusp}
  {L : letI := cuspAction hΓ; T.Tet → C(Splx 3, (h.ballSystem hΓ).Hat)}

/-- Equivariant vectors at the corners of the subdivided lifts are glued at the sides. -/
theorem IsCompleted.exists_smul_centre (hC : IsCompleted hΓ h str p L) (hL : IsLifted hI S str q)
    (hp : ∀ t a, (p t a).1 = q t a) {u : letI := cuspAction hΓ; (h.ballSystem hΓ).Hat → SignedVec}
    (hu : letI := cuspAction hΓ; ∀ (γ : S.Γ) x, u (γ • x) = (lift hΓ).toFun γ • u x) (t : T.Tet)
    (i : Fin 4) :
    ∃ A : SL(2, ℂ), ∀ s : Finset (Fin 4), s.Nonempty → i ∉ s → A • u (L t (centre s)) =
      u (L (T.neighbourSide t i).1 (centre (s.map (T.gluingPerm t i).toEmbedding))) := by
  let _ := cuspAction hΓ
  obtain ⟨γ, hγ⟩ := hC.exists_smul_eq hL hp t i
  refine ⟨(lift hΓ).toFun γ, fun s hs hi => ?_⟩
  rw [← hu, hγ _ (not_ne_iff.1 fun h0 => hi ((centre_ne_zero_iff hs).1 h0)), map_centre hs]

/-- The barycentre of one vertex. -/
theorem centre_singleton (a : Fin 4) : centre {a} = stdSimplex.vertex a :=
  eq_vertex_of_eq_one (by rw [centre_apply (Finset.singleton_nonempty a)]; simp)

variable {v : S.Cusp → SignedVec}

/-- Equivariant vectors at the vertices are glued at the sides. -/
theorem IsLifted.exists_smul_vertex (hL : IsLifted hI S str q) (hΓ : S.IsOriented)
    (hv : letI := cuspAction hΓ; ∀ (γ : S.Γ) p, v (γ • p) = (lift hΓ).toFun γ • v p)
    (hp : ∀ t a, (p t a).1 = q t a) (t : T.Tet) (i : Fin 4) :
    ∃ A : SL(2, ℂ), ∀ b, b ≠ i →
      A • v (p t b) = v (p (T.neighbourSide t i).1 (T.gluingPerm t i b)) := by
  let _ := cuspAction hΓ
  obtain ⟨A, hA, -, hq⟩ := hL.exists_side t i
  refine ⟨(lift hΓ).toFun ⟨moebius A, hA⟩, fun b hb => ?_⟩
  rw [← hv]
  refine congrArg v (Subtype.ext ?_)
  rw [hp, ← hq b hb, ← hp]
  exact SiteCells.moebiusAtInfinity_eq_of_moebius_eq (moebius_lift hΓ ⟨moebius A, hA⟩) _

/-- Vectors at the vertices of the lifts, with their points at infinity and matrices that glue them
at the sides. -/
theorem IsLifted.exists_vectors (hL : IsLifted hI S str q) (hq : ∀ t, Function.Injective (q t))
    (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b) :
    letI := cuspAction hΓ
    ∃ (v : S.Cusp → SignedVec) (p : T.Tet → Fin 4 → S.Cusp),
      (∀ (γ : S.Γ) p, v (γ • p) = (lift hΓ).toFun γ • v p) ∧ (∀ p, (v p).point = p.1) ∧
      (∀ t a, (p t a).1 = q t a) ∧ (∀ t a b, a ≠ b → areaSq (v (p t a)) (v (p t b)) ≠ 0) ∧
      ∀ t i, ∃ A : SL(2, ℂ), ∀ b, b ≠ i →
        A • v (p t b) = v (p (T.neighbourSide t i).1 (T.gluingPerm t i b)) := by
  let _ := cuspAction hΓ
  obtain ⟨v, hv, hvp⟩ := h.exists_vectors hΓ
  obtain ⟨p, -, hp, -⟩ := hL.exists_isCompleted hΓ h
  exact ⟨v, p, hv, hvp, hp, fun t a b hab => SignedVec.areaSq_ne_zero
    (by rw [hvp, hvp, hp, hp]; exact (hq t).ne hab), hL.exists_smul_vertex hΓ hv hp⟩

/-- **The values of the two kinds of triangulations are opposite.** -/
theorem IsLifted.sum_tetValue {M : Type*} [AddCommGroup M] {Φ : ℂ → ℤ → ℤ → M}
    (hΦ : IsAlternatingCocycle Φ) (hT : T.IsOrientedIdeal) (hL : IsLifted hT.1 S str q)
    (hq : ∀ t, Function.Injective (q t)) (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    (hdeg : ∀ t, ∀ u ∈ Hyperbolic.openSimplex,
      Carries stdClass (-stdClass) (liftCoord (str t)) u)
    (hv : letI := cuspAction hΓ; ∀ (γ : S.Γ) p, v (γ • p) = (lift hΓ).toFun γ • v p)
    (hvp : ∀ p, (v p).point = p.1) (hp : ∀ t a, (p t a).1 = q t a) {D : T.Tet → Simplex 4}
    (hDv : ∀ t a, (D t).vertex a = v (p t a))
    (hDl : ∀ t i b c, b ≠ i → c ≠ i → (D (T.neighbourSide t i).1).len (T.gluingPerm t i b)
      (T.gluingPerm t i c) = (D t).len b c)
    {K : OrderedGluing} {ε : Fin K.numTet → ℤ} {φ : C(K.Space, CuspCompactification S.Γ)}
    (hφ : HasDegreeOne K ε φ) (I : IdealizationData S.Γ K φ)
    {F : Fin K.numTet → FlattenedBloch.Flattening} (hF : ∀ t, (F t).z = I.shape t)
    (hs : FlattenedBloch.IsStrongFlattening K ε F) :
    ∑ t, ε t • Φ (F t).z.1 (F t).p (F t).q = -∑ t, tetValue Φ (D t) := by
  let _ := cuspAction hΓ
  obtain ⟨p', L, hp', hC⟩ := hL.exists_isCompleted hΓ h
  obtain rfl : p' = p := funext fun t => funext fun a => Subtype.ext ((hp' t a).trans (hp t a).symm)
  obtain ⟨u, hu, huv, hne⟩ := exists_generic_vectors hΓ h hv hvp
    {e | ∃ t, ∃ s s' : Finset (Fin 4), (s.Nonempty ∧ s'.Nonempty ∧ s ≠ s') ∧
      (L t (centre s), L t (centre s')) = e}
    ((finite_range fun x : T.Tet × Finset (Fin 4) × Finset (Fin 4) =>
      (L x.1 (centre x.2.1), L x.1 (centre x.2.2))).subset
        fun e ⟨t, s, s', _, he⟩ => ⟨(t, s, s'), he⟩)
    (by
      rintro _ ⟨t, s, s', ⟨hs, hs', hss⟩, rfl⟩ e
      exact hss (centre_injOn hs hs' (hC.injective hL hp hq t e)))
  have hne' : ∀ t s s', s.Nonempty → s'.Nonempty → s ≠ s' →
      areaSq (u (L t (centre s))) (u (L t (centre s'))) ≠ 0 := fun t s s' hs hs' hss =>
    hne (L t (centre s), L t (centre s')) ⟨t, s, s', ⟨hs, hs', hss⟩, rfl⟩
  have hcyc := hC.isDecoratedCycle_flag hT hL hp hu huv hne'
  obtain ⟨D₀, hD₀, hcyc₀⟩ :=
    exists_isDecoratedCycle hΓ h hv hvp φ.continuous I hφ.isOrientation hF hs
  -- the classes at a point off the ends
  obtain ⟨V, -, ⟨y, hy⟩, hV⟩ := h.exists_isOpen_disjoint_ends hΓ
  obtain ⟨x, rfl⟩ := S.proj_surj y
  obtain ⟨c, -, hc⟩ := exists_simplexClass
  obtain ⟨ν, hν, hfam⟩ := AdmissibleData.exists_pointClass (S := S) hΓ
  have h1 := hC.relativeClass_flag hL hdeg hc hν hfam hcyc.sbdry_eq_zero x
  have h2 := relativeClass_hatLift hΓ h hφ I hc hν x
  have hval := hcyc₀.sum_eq hv hcyc.neg Φ hΦ.fiveTerm (disjoint_left.1 hV hy) ?_
  · have hflags := sum_flags hΦ hT (fun t s => u (L t (centre s))) hne'
      (hC.exists_smul_centre hL hp hu) D
      (fun t b => by rw [hDv, centre_singleton, hC.vertex, huv]) hDl
      (fun t π => DecoratedSimplex.Simplex.ofVertices
        (fun k => u (L t (centre (flagSet π k)))) fun _ _ hik => hne' t _ _ (flagSet_nonempty _ _)
          (flagSet_nonempty _ _) ((flagSet_injective π).ne hik)) fun t π => ⟨_, rfl⟩
    have h₀ : ∀ t, Φ (F t).z.1 (F t).p (F t).q = tetValue Φ (D₀ t) := fun t => by
      rw [← hD₀]
      rfl
    simp only [h₀]
    rw [← hflags, ← Fintype.sum_prod_type', ← Finset.sum_neg_distrib]
    exact hval.trans (Finset.sum_congr rfl fun j _ => neg_smul _ _)
  · rw [h2, show (∑ j : T.Tet × Equiv.Perm (Fin 4), single ((L j.1).comp (flagCell j.2))
        (-(Equiv.Perm.sign j.2 : ℤ))) = -∑ j : T.Tet × Equiv.Perm (Fin 4),
          single ((L j.1).comp (flagCell j.2)) (Equiv.Perm.sign j.2 : ℤ) by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ => single_neg _ _, map_neg,
      relativeClass_neg hcyc.sbdry_eq_zero, h1, neg_zsmul, neg_neg]

end FurtherNotions.UnorderedGluing
