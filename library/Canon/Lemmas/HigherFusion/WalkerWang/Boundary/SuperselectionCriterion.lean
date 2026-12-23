/-
Sectors and the superselection criterion for representations.
-/
import Canon.Lemmas.HigherFusion.WalkerWang.Boundary.ExchangeExists

/-!
# The sectors are the representations of the superselection criterion

A representation of the observables satisfies the superselection criterion when, on the
observables outside any one cone, it is unitarily equivalent to the given representation. With Haag
duality for cones these representations are, up to unitary equivalence, the given one followed by
the sectors.

## Main results

* `HigherFusion.WalkerWang.exists_starAlgHom_tendsto`: limits of star homomorphisms.
* `HigherFusion.WalkerWang.exists_isSector_iff`: the comparison.
-/

open Quantum.Lattice Filter Topology

namespace HigherFusion.WalkerWang

/-- Endomorphisms `φ i` of a C*-algebra whose values on a dense set are eventually constant along a
filter converge pointwise to an endomorphism. -/
theorem exists_starAlgHom_tendsto {B : Type*} [CStarAlgebra B] {I : Type*} {F : Filter I} [F.NeBot]
    (φ : I → (B →⋆ₐ[ℂ] B)) {S : Set B} (hS : Dense S) (h : ∀ x ∈ S, ∃ y, ∀ᶠ i in F, φ i x = y) :
    ∃ ρ : B →⋆ₐ[ℂ] B, ∀ x, Tendsto (fun i => φ i x) F (𝓝 (ρ x)) := by
  have hlim : ∀ x, ∃ y, Tendsto (fun i => φ i x) F (𝓝 y) := fun x => by
    refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun e he => ?_⟩)
    obtain ⟨x', hx', hxx'⟩ := Metric.mem_closure_iff.1 (hS x) (e / 2) (half_pos he)
    obtain ⟨y, hy⟩ := h x' hx'
    refine ⟨Metric.ball y (e / 2), mem_map.2 ?_, fun a ha b hb => ?_⟩
    · filter_upwards [hy] with i hi
      rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm, ← hi, ← map_sub]
      exact (NonUnitalStarAlgHom.norm_apply_le (φ i) _).trans_lt (by rwa [← dist_eq_norm])
    · linarith [dist_triangle_right a b y, Metric.mem_ball.1 ha, Metric.mem_ball.1 hb]
  choose ρ hρ using hlim
  exact ⟨{ toFun := ρ
           map_one' := tendsto_nhds_unique (hρ 1) (by simp)
           map_mul' := fun x y => tendsto_nhds_unique (hρ (x * y)) (by
             simpa using (hρ x).mul (hρ y))
           map_zero' := tendsto_nhds_unique (hρ 0) (by simp)
           map_add' := fun x y => tendsto_nhds_unique (hρ (x + y)) (by
             simpa using (hρ x).add (hρ y))
           commutes' := fun r => tendsto_nhds_unique (hρ (algebraMap ℂ B r)) (by
             simp only [AlgHomClass.commutes]
             exact tendsto_const_nhds)
           map_star' := fun x => tendsto_nhds_unique (hρ (star x)) (by
             simp only [map_star]
             exact (hρ x).star) }, hρ⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The unitary operator of `H` that carries one identification `W` of `K` with `H` to another one,
`U`. -/
private noncomputable def turn (U W : K ≃ₗᵢ[ℂ] H) : H →L[ℂ] H :=
  ((W.symm.trans U : H ≃ₗᵢ[ℂ] H) : H →L[ℂ] H)

omit [CompleteSpace H] [CompleteSpace K] in
private theorem turn_apply (U W : K ≃ₗᵢ[ℂ] H) (v : H) : turn U W v = U (W.symm v) := rfl

omit [CompleteSpace H] [CompleteSpace K] in
private theorem turn_mul (U W X : K ≃ₗᵢ[ℂ] H) : turn U W * turn W X = turn U X :=
  ContinuousLinearMap.ext fun v => by
    rw [mul_apply_eq_comp, turn_apply, turn_apply, turn_apply, W.symm_apply_apply]

omit [CompleteSpace H] [CompleteSpace K] in
private theorem turn_self (U : K ≃ₗᵢ[ℂ] H) : turn U U = 1 :=
  ContinuousLinearMap.ext fun v => U.apply_symm_apply v

omit [CompleteSpace K] in
private theorem star_turn (U W : K ≃ₗᵢ[ℂ] H) : star (turn U W) = turn W U :=
  LinearIsometryEquiv.star_eq_symm _

omit [CompleteSpace H] [CompleteSpace K] in
private theorem commute_turn {U W : K ≃ₗᵢ[ℂ] H} {p : K →L[ℂ] K} {q : H →L[ℂ] H}
    (hU : ∀ v, U (p v) = q (U v)) (hW : ∀ v, W (p v) = q (W v)) : Commute (turn U W) q :=
  ContinuousLinearMap.ext fun v => by
    have h : W.symm (q v) = p (W.symm v) := by
      rw [LinearIsometryEquiv.symm_apply_eq, hW, W.apply_symm_apply]
    rw [mul_apply_eq_comp, mul_apply_eq_comp, turn_apply, turn_apply, h, hU]

variable {M : Type} [Fintype M] [DecidableEq M] {T : FusionTheory M} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset Site, VolumeOp (localDim T) X →⋆ₐ[ℂ] A}
  {hι : IsQuasiLocalAlgebra (localDim T) ι} {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} {θ₀ : ℝ}

/-- **Sectors are the representations of the superselection criterion.** Let `π` have Haag duality
for cones. A representation `π'` of the observables is, outside each cone, unitarily equivalent to
`π` if and only if it is unitarily equivalent to `π` followed by a sector. -/
theorem exists_isSector_iff
    (hH : ∀ (C : Cone θ₀) (y : H →L[ℂ] H), (∀ a ∈ hι.regionAlgebra C.sitesᶜ, Commute y (π a)) →
      y ∈ regionVonNeumann hι π C.sites)
    (π' : A →⋆ₐ[ℂ] (K →L[ℂ] K)) :
    (∃ ρ : auxiliaryAlgebra hι π θ₀ →⋆ₐ[ℂ] auxiliaryAlgebra hι π θ₀, IsSector hι π ρ ∧
      ∃ U : K ≃ₗᵢ[ℂ] H, ∀ a v,
        U (π' a v) = (ρ ⟨π a, apply_mem_auxiliaryAlgebra hι π θ₀ a⟩ : H →L[ℂ] H) (U v)) ↔
    ∀ C : Cone θ₀, ∃ U : K ≃ₗᵢ[ℂ] H, ∀ a ∈ hι.regionAlgebra C.sitesᶜ, ∀ v,
      U (π' a v) = π a (U v) := by
  constructor
  · rintro ⟨ρ, hρ, U, hU⟩ C
    obtain ⟨u, hu⟩ := hρ.transportable C
    have hu' : (u : H →L[ℂ] H) ∈ unitary (H →L[ℂ] H) := Unitary.mem_iff.2
      ⟨congrArg Subtype.val (Unitary.star_mul_self_of_mem hu.1),
        congrArg Subtype.val (Unitary.mul_star_self_of_mem hu.1)⟩
    refine ⟨U.trans (Unitary.linearIsometryEquiv ⟨u, hu'⟩), fun a ha v => ?_⟩
    have h := congrArg (fun x : auxiliaryAlgebra hι π θ₀ => (x : H →L[ℂ] H) (U v))
      (hu.2.1 ⟨π a, apply_mem_auxiliaryAlgebra hι π θ₀ a⟩ a ha rfl)
    exact (congrArg (u : H →L[ℂ] H) (hU a v)).trans h
  · intro h
    choose U hU using h
    obtain ⟨C₀, -⟩ := Cone.exists_subset_sites θ₀ (∅ : Finset Site)
    choose d hd using fun C : Cone θ₀ => C.exists_disjoint
    have hmem : ∀ C D : Cone θ₀, turn (U C) (U D) ∈ auxiliaryAlgebra hι π θ₀ := fun C D => by
      obtain ⟨E, hCE, hDE⟩ := C.exists_supset D
      exact mem_auxiliaryAlgebra_of_cone hι π E (hH E _ fun a ha => commute_turn
        (hU C a (regionAlgebra_mono hι (Set.compl_subset_compl.2 hCE) ha))
        (hU D a (regionAlgebra_mono hι (Set.compl_subset_compl.2 hDE) ha)))
    let q : Cone θ₀ → Cone θ₀ → unitary (auxiliaryAlgebra hι π θ₀) := fun C D =>
      ⟨⟨turn (U C) (U D), hmem C D⟩, Unitary.mem_iff.2
        ⟨Subtype.ext (by
          change star (turn (U C) (U D)) * turn (U C) (U D) = 1
          rw [star_turn, turn_mul, turn_self]),
        Subtype.ext (by
          change turn (U C) (U D) * star (turn (U C) (U D)) = 1
          rw [star_turn, turn_mul, turn_self])⟩⟩
    have hq : ∀ C D E : Cone θ₀, q C D * q D E = q C E := fun C D E =>
      Subtype.ext (Subtype.ext (turn_mul _ _ _))
    have hcone : ∀ C D E : Cone θ₀, Disjoint C.sites D.sites → Disjoint C.sites E.sites →
        ∀ x : auxiliaryAlgebra hι π θ₀, (x : H →L[ℂ] H) ∈ regionVonNeumann hι π C.sites →
          innerEnd hι π (q D E) x = x := by
      intro C D E hD hE x hx
      have hc : Commute x (q D E : auxiliaryAlgebra hι π θ₀) := Subtype.ext
        (StarAlgHom.commute_of_mem_generatedVonNeumannAlgebra hx fun b => (commute_turn
          (hU D b (regionAlgebra_mono hι hD.subset_compl_right b.2))
          (hU E b (regionAlgebra_mono hι hE.subset_compl_right b.2))).symm)
      rw [innerEnd_apply, ← hc.eq, mul_assoc, Unitary.mul_star_self_of_mem (q D E).2, mul_one]
    let F : Filter (Cone θ₀) := ⨅ C : Cone θ₀, 𝓟 {G | C.sites ⊆ G.sites}
    have : F.NeBot := by
      have : Nonempty (Cone θ₀) := ⟨C₀⟩
      refine iInf_neBot_of_directed' (fun C D => ?_) fun C => principal_neBot_iff.2
        ⟨C, Set.Subset.refl C.sites⟩
      obtain ⟨E, hCE, hDE⟩ := C.exists_supset D
      exact ⟨E, principal_mono.2 fun G hG => hCE.trans hG,
        principal_mono.2 fun G hG => hDE.trans hG⟩
    have hconst : ∀ C E : Cone θ₀, Disjoint C.sites E.sites → ∀ x : auxiliaryAlgebra hι π θ₀,
        (x : H →L[ℂ] H) ∈ regionVonNeumann hι π C.sites →
          ∀ᶠ G in F, innerEnd hι π (q C₀ (d G)) x = innerEnd hι π (q C₀ E) x := by
      intro C E hE x hx
      filter_upwards [mem_iInf_of_mem C (mem_principal_self _)] with G hG
      have h := hcone C E (d G) hE ((hd G).mono_left hG) x hx
      rw [← hq C₀ E (d G)]
      conv_rhs => rw [← h]
      simp only [innerEnd_apply, Submonoid.coe_mul, star_mul, mul_assoc]
    let _ : CStarAlgebra (auxiliaryAlgebra hι π θ₀) :=
      have : IsClosed (auxiliaryAlgebra hι π θ₀ : Set (H →L[ℂ] H)) :=
        StarSubalgebra.isClosed_topologicalClosure _
      StarSubalgebra.cstarAlgebra _
    obtain ⟨ρ, hρ⟩ := exists_starAlgHom_tendsto (fun G => innerEnd hι π (q C₀ (d G)))
      (dense_cone (hι := hι) (π := π) (θ₀ := θ₀))
      fun x ⟨C, hC⟩ => ⟨_, hconst C (d C) (hd C) x hC⟩
    have hval : ∀ C E : Cone θ₀, Disjoint C.sites E.sites → ∀ x : auxiliaryAlgebra hι π θ₀,
        (x : H →L[ℂ] H) ∈ regionVonNeumann hι π C.sites → ρ x = innerEnd hι π (q C₀ E) x :=
      fun C E hE x hx => tendsto_nhds_unique (hρ x) (tendsto_const_nhds.congr'
        ((hconst C E hE x hx).mono fun _ => Eq.symm))
    have hobs : ∀ a : A, (ρ ⟨π a, apply_mem_auxiliaryAlgebra hι π θ₀ a⟩ : H →L[ℂ] H) =
        (U C₀).conjStarAlgEquiv (π' a) := by
      have hc : ∀ f : A →⋆ₐ[ℂ] (H →L[ℂ] H), Continuous f := fun f =>
        AddMonoidHomClass.continuous_of_bound f 1 fun a => by
          simpa using NonUnitalStarAlgHom.norm_apply_le f a
      refine congrFun (Continuous.ext_on hι.dense
        (hc (((auxiliaryAlgebra hι π θ₀).subtype.comp ρ).comp
          (π.codRestrict _ (apply_mem_auxiliaryAlgebra hι π θ₀))))
        (hc ((U C₀).conjStarAlgEquiv.toStarAlgHom.comp π')) fun b hb => ?_)
      obtain ⟨X, x, rfl⟩ := Set.mem_iUnion.1 hb
      obtain ⟨C, hC⟩ := Cone.exists_subset_sites θ₀ X
      have hx := apply_mem_regionAlgebra hι X hC x
      have hx' := hU (d C) _ (regionAlgebra_mono hι (hd C).subset_compl_right hx)
      change (ρ ⟨π (ι X x), _⟩ : H →L[ℂ] H) = (U C₀).conjStarAlgEquiv (π' (ι X x))
      rw [hval C (d C) (hd C) _ (apply_mem_regionVonNeumann hι π hx)]
      refine ContinuousLinearMap.ext fun v => ?_
      change turn (U C₀) (U (d C)) (π (ι X x) (star (turn (U C₀) (U (d C))) v)) = _
      rw [star_turn, turn_apply, turn_apply, ← hx', LinearIsometryEquiv.symm_apply_apply,
        LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
    have ht : ∀ C, IsTransporter hι π ρ C (q C C₀) := by
      refine fun C => ⟨(q C C₀).2, fun x a ha hx => ?_, fun D hD x hx => ?_⟩
      · obtain rfl : x = ⟨π a, apply_mem_auxiliaryAlgebra hι π θ₀ a⟩ := Subtype.ext hx
        refine Subtype.ext (ContinuousLinearMap.ext fun v => ?_)
        change turn (U C) (U C₀) ((ρ ⟨π a, _⟩ : H →L[ℂ] H) v) = π a (turn (U C) (U C₀) v)
        rw [hobs, turn_apply, turn_apply, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
          LinearIsometryEquiv.symm_apply_apply, hU C a ha]
      · have h1 : (q C C₀ : auxiliaryAlgebra hι π θ₀) * (q C₀ C : auxiliaryAlgebra hι π θ₀) = 1 :=
          Subtype.ext ((turn_mul _ _ _).trans (turn_self _))
        have h2 : star (q C₀ C : auxiliaryAlgebra hι π θ₀) = q C C₀ := Subtype.ext (star_turn _ _)
        rw [hval D C hD x hx, innerEnd_apply, ← mul_assoc, ← mul_assoc, h1, one_mul, h2]
    refine ⟨ρ, ⟨⟨C₀, ?_⟩, fun C => ⟨_, ht C⟩⟩, U C₀, fun a v => ?_⟩
    · have h1 : (q C₀ C₀ : auxiliaryAlgebra hι π θ₀) = 1 := Subtype.ext (turn_self _)
      exact h1 ▸ ht C₀
    · rw [hobs, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
        LinearIsometryEquiv.symm_apply_apply]

end HigherFusion.WalkerWang
