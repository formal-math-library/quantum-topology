/-
The torus bundle of the deformations of the maps with discs.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.BorderedSections
import Canon.Lemmas.GromovWitten.FixedMaps.CentredSequence
import Canon.Lemmas.GromovWitten.FixedMaps.LocusAlgebra

/-!
# The deformations of the maps with discs as a torus bundle

Let `u` be a map to the resolved conifold with boundary on the brane of a torus knot that consists
of a closed stable map `f` and of invariant discs.  A deformation of `u` gives a section of `f^*TX`
whose values at the discs lie in the line along which the centre of a disc can move.  The discs add
one plane for each of some speeds with which the circle turns it, and a real line for each disc that
the circle fixes.  So the part that the circle moves forms a torus bundle.

## Main results

* `GromovWitten.FixedMaps.exists_equiv_discH0Generator`: the deformations of a disc, with the circle
  and the convergence of sections.
* `GromovWitten.FixedMaps.hasRealFibres_joinSections`: the deformations of the maps with discs.
-/

open Complex Filter Set Topology
open GromovWitten.TorusKnotBrane FurtherNotions.TorusKnotBrane

noncomputable section

namespace GromovWitten.FixedMaps

section disc

variable {P Q μ : ℕ} (hP : 0 < P) (hQ : 0 < Q) (hμ : 0 < μ) (ε : ℝ)

/-- **The deformations of a disc** are given by the value at the centre, a complex number for each
of the smaller weights, and a real number for turning the disc in itself.  Sections converge if and
only if these do so. -/
theorem exists_equiv_discH0Generator :
    ∃ L : discH0 P Q ε μ ≃ₗ[ℝ]
        centreLine P Q × (Finset.Ioo 0 (min (P * μ) (Q * μ)) → ℂ) × ℝ,
      (∀ v, ((L v).1 : Fin 3 → ℂ) = deformationCentre P Q ε μ v) ∧
      (∀ v, (L (discH0Generator hP hQ hμ ε v)).2 = (fun k => k * I * (L v).2.1 k, 0)) ∧
      ∀ {α : Type} {l : Filter α} (v : α → discH0 P Q ε μ) (v₀ : discH0 P Q ε μ),
        (∀ z, Tendsto (fun k => (v k).1.1 z) l (𝓝 (v₀.1.1 z))) ↔
          Tendsto (fun k => L (v k)) l (𝓝 (L v₀)) := by
  obtain ⟨L, h1, h2, h3⟩ := exists_equiv_discH0 hP hQ hμ ε
  let T : centreLine P Q × (Finset.Ioo 0 (min (P * μ) (Q * μ)) → ℂ) × ℝ →ₗ[ℝ] ℂ → Fin 3 → ℂ :=
    puncturedSections.subtype ∘ₗ
      (interiorSections P Q μ ⊓ boundarySections P Q ε μ).toSubmodule.subtype ∘ₗ L.symm.toLinearMap
  have hT : IsClosedEmbedding T := LinearMap.isClosedEmbedding_of_injective
    (LinearMap.ker_eq_bot.2 fun x y h => L.symm.injective (Subtype.ext (Subtype.ext h)))
  have h4 {α : Type} {l : Filter α} (v : α → discH0 P Q ε μ) (v₀ : discH0 P Q ε μ) :
      (∀ z, Tendsto (fun k => (v k).1.1 z) l (𝓝 (v₀.1.1 z))) ↔
        Tendsto (fun k => L (v k)) l (𝓝 (L v₀)) := by
    have h5 (w : discH0 P Q ε μ) : T (L w) = w.1.1 :=
      congrArg (fun w : discH0 P Q ε μ => w.1.1) (L.symm_apply_apply w)
    rw [hT.isEmbedding.tendsto_nhds_iff, h5, tendsto_pi_nhds]
    exact forall_congr' fun z => iff_of_eq (congrArg (Tendsto · _ _)
      (funext fun k => (congrFun (h5 (v k)) z).symm))
  refine ⟨L, h1, fun v => ?_, h4⟩
  have h5 : Tendsto (fun θ : ℝ => L (θ⁻¹ • ((discH0 P Q ε μ).ρ (Circle.exp θ) v - v))) (𝓝[≠] 0)
      (𝓝 (L (discH0Generator hP hQ hμ ε v))) := (h4 _ _).1 fun z => tendsto_pi_nhds.2 fun i => by
    refine (hasDerivAt_iff_tendsto_slope.1 (hasDerivAt_sectionRotation v.1 z i)).congr fun θ => ?_
    rw [slope_def_module, sub_zero, Circle.exp_zero, map_one]
    rfl
  refine Prod.ext (funext fun k => ?_) ?_
  · have h6 : HasDerivAt (fun θ : ℝ => (Circle.exp θ : ℂ) ^ (k : ℕ) * (L v).2.1 k)
        (k * I * (L v).2.1 k) 0 := by
      have h7 : HasDerivAt (fun θ : ℝ => cexp (θ * I)) I 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const I).cexp
      simpa using (h7.pow k).mul_const ((L v).2.1 k)
    refine tendsto_nhds_unique ((((continuous_apply k).comp
      (continuous_fst.comp continuous_snd)).tendsto _).comp h5)
        ((hasDerivAt_iff_tendsto_slope.1 h6).congr fun θ => ?_)
    rw [slope_def_module, sub_zero, Circle.exp_zero]
    simp [h2]
  · refine tendsto_nhds_unique (((continuous_snd.comp continuous_snd).tendsto _).comp h5)
      (tendsto_const_nhds.congr fun θ => ?_)
    simp [h3]

end disc

variable {g d h n a b e P Q : ℕ} {Γ : FixedGraph g d h a b e} {m : Fin n → Fin a ⊕ Fin b}
  {μ : Fin h → ℕ} (hP : 0 < P) (hQ : 0 < Q) (hμ : ∀ j, 0 < μ j) (ε : ℝ)
  {hV : ∀ v ∈ centreLine P Q, (fun i => braneWeights P Q 1 i.rev * v i) ∈ centreLine P Q}
  {S : TorusBundle (fun v => (Γ.genus v : ℕ)) (numPoints Γ m)}

/-- **The deformations of the maps with discs that the circle moves form a torus bundle**: the sum
of that of the sections over the closed part with values in a line at the discs, and of planes of
the weights `0 < k / μ_j < min P Q` for the discs. -/
theorem hasRealFibres_joinSections
    (hS : S.HasFibres (.centredSections Γ m (-(P + Q)) (braneWeights P Q 1) (centreLine P Q) hV))
    (hw : ∀ i, (S.weight i).im = 0) :
    (S.moving.sum (discDeformationLines Γ m μ P Q)).HasRealFibres
      (NaturalRealRepresentation.joinSections hP hQ hμ ε).moving := by
  choose L hL1 hL2 hL3 using fun j => exists_equiv_discH0Generator hP hQ (hμ j) ε
  have h1 : (discDeformationLines Γ m μ P Q).HasRealFibres (.pi fun j => .pi
      fun k : Finset.Ioo 0 (min (P * μ j) (Q * μ j)) =>
        (NaturalRepresentation.line Γ m ((k : ℕ) / (μ j : ℂ))).toReal) :=
    .pi fun j => .pi fun k => (TorusBundle.hasFibres_line Γ m _ _).toReal fun _ =>
      (div_natCast_im _ _).trans (by rw [natCast_im, zero_div])
  let E : NaturalRealRepresentation Γ m := .joinSections hP hQ hμ ε
  let F := (NaturalRepresentation.centredSections Γ m (-(P + Q)) (braneWeights P Q 1)
    (centreLine P Q) hV).toReal
  have h2 (A : AssembledMap Γ m) (x : E.space A) (j : Fin h) :
      A.map.discValue j x.1.1 = deformationCentre P Q ε (μ j) (x.1.2 j) :=
    funext fun i => sub_eq_zero.1 (congrFun₂ (LinearMap.mem_ker.1 x.2) j i)
  let c (A : AssembledMap Γ m) : E.space A →ₗ[ℝ] F.space A :=
    { toFun := fun x => ⟨x.1.1, StableMap.mem_centredSections.2 fun j =>
        (h2 A x j).trans (hL1 j _).symm ▸ (L j (x.1.2 j)).1.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let M (A : AssembledMap Γ m) :
      E.space A →ₗ[ℝ] ∀ j, Finset.Ioo 0 (min (P * μ j) (Q * μ j)) → ℂ :=
    { toFun := fun x j => (L j (x.1.2 j)).2.1
      map_add' := fun x y => funext fun j => congrArg (·.2.1) (map_add (L j) (x.1.2 j) (y.1.2 j))
      map_smul' := fun r x => funext fun j => congrArg (·.2.1) (map_smul (L j) r (x.1.2 j)) }
  let f (A : AssembledMap Γ m) :=
    ((c A).restrict (p := LinearMap.range (E.generator A)) (q := LinearMap.range (F.generator A))
      (by rintro _ ⟨x, rfl⟩; exact ⟨c A x, rfl⟩)).prod (M A ∘ₗ Submodule.subtype _)
  have h3 (A : AssembledMap Γ m) (x : E.space A) (j : Fin h) :
      (L j ((E.generator A x).1.2 j)).2 =
        (fun k : Finset.Ioo 0 (min (P * μ j) (Q * μ j)) =>
          I * ((k : ℕ) / (μ j : ℂ) * (L j (x.1.2 j)).2.1 k), 0) := by
    refine (congrArg (·.2) (map_smul (L j) (μ j : ℝ)⁻¹
      (discH0Generator hP hQ (hμ j) ε (x.1.2 j)))).trans ?_
    change (μ j : ℝ)⁻¹ • (L j (discH0Generator hP hQ (hμ j) ε (x.1.2 j))).2 = _
    rw [hL2]
    refine Prod.ext (funext fun k => ?_) (smul_zero _)
    change (μ j : ℝ)⁻¹ • ((k : ℂ) * I * (L j (x.1.2 j)).2.1 k) = _
    rw [real_smul]
    push_cast
    ring
  have hf (A : AssembledMap Γ m) : Function.Bijective (f A) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun q => ?_⟩
    · obtain ⟨_, x, rfl⟩ := x
      set y := E.generator A x
      have h4 : y.1.1 = 0 := congrArg (fun q => q.1.1.1) hx
      have h5 (j) : (L j (y.1.2 j)).2.1 = 0 := congrFun (congrArg Prod.snd hx) j
      refine Subtype.ext (Subtype.ext (Prod.ext h4 (funext fun j => (L j).map_eq_zero_iff.1
        (Prod.ext (Subtype.ext ?_) (Prod.ext (h5 j) (congrArg Prod.snd (h3 A x j) :))))))
      refine (hL1 j _).trans ((h2 A y j).symm.trans ?_)
      rw [h4]
      exact map_zero _
    · obtain ⟨⟨_, σ, rfl⟩, b⟩ := q
      choose s hs using fun j => (L j).surjective
        (⟨A.map.discValue j σ.1, StableMap.mem_centredSections.1 σ.2 j⟩,
          fun k => μ j / (k.1 * I) * b j k, 0)
      have hσ : (σ.1, s) ∈ LinearMap.ker (nodeDifference A.map P Q ε μ) :=
        funext₂ fun j i => sub_eq_zero.2 (congrFun ((hL1 j (s j)).symm.trans
          (congrArg (fun q => (q.1 : Fin 3 → ℂ)) (hs j))) i).symm
      refine ⟨⟨_, ⟨(σ.1, s), hσ⟩, rfl⟩, Prod.ext rfl (funext₂ fun j k => ?_)⟩
      refine (congrFun (congrArg Prod.fst (h3 A ⟨(σ.1, s), hσ⟩ j)) k).trans ?_
      have h7 : (μ j : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (hμ j).ne'
      have h8 : ((k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.mem_Ioo.1 k.2).1.ne'
      refine (congrArg (fun z => I * ((k : ℕ) / (μ j : ℂ) * z))
        (congrFun (congrArg (·.2.1) (hs j)) k)).trans ?_
      field_simp
  refine ((hS.toReal hw).moving.sum h1).congr (fun A => .ofBijective (f A) (hf A))
    (fun A x => Prod.ext rfl (funext₂ fun j k => congrFun (congrArg Prod.fst (h3 A x.1 j)) k))
    (fun _ _ => rfl) fun {A D H} _ x x₀ => ⟨fun hx => ⟨hx.1, fun j k => ?_⟩, fun hx => ⟨hx.1,
      fun j => (hL3 j _ _).2 ?_⟩⟩
  · exact (((continuous_apply k).comp (continuous_fst.comp continuous_snd)).tendsto _).comp
      ((hL3 j _ _).1 (hx.2 j))
  · refine (tendsto_subtype_rng.2 ?_).prodMk_nhds
      ((tendsto_pi_nhds.2 (hx.2 j)).prodMk_nhds ?_)
    · have h4 (A : AssembledMap Γ m) (x : E.space A) :
          ((L j (x.1.2 j)).1 : Fin 3 → ℂ) = A.map.discValue j x.1.1 :=
        (hL1 j _).trans (h2 A x j).symm
      exact h4 A x₀.1 ▸ (tendsto_discValue hx.1 j).congr fun k => (h4 (D k) (x k).1).symm
    · have h4 (A : AssembledMap Γ m) (x : E.moving.space A) : (L j (x.1.1.2 j)).2.2 = 0 := by
        obtain ⟨_, x, rfl⟩ := x
        exact congrArg Prod.snd (h3 A x j)
      exact h4 A x₀ ▸ tendsto_const_nhds.congr fun k => (h4 (D k) (x k)).symm

end GromovWitten.FixedMaps
