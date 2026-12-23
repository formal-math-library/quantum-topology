import Canon.Lemmas.LanglandsSpectral.HK.DetTorsion.RatioScalar
import Canon.Lemmas.LanglandsSpectral.HK.RelativeDet.Steps

/-!
# Classes of nested inclusions and ratios

For inclusions of two complexes in a third, the smaller inside the larger, with classes that map
onto each other, the smaller complex is included in the larger with cokernel in degree zero, and
two systems of classes of one inclusion are identified.  The ratios of the two inclusions are
carried into each other by wedging with these classes, so a map of exterior powers corresponds to
sections of the two lines at one of them exactly when the map carried from it does at the other.

## Main results

* `LanglandsTheory.exists_inclusion_of_classes`, `LanglandsTheory.exists_classesEquiv`
* `LanglandsTheory.carriesWedge_ratioMap_of_basis`
* `LanglandsTheory.isRatioAt_of_carriesWedge`, `LanglandsTheory.isRatioAt_of_carriesWedge_down`
-/

noncomputable section

universe u

open Matrix Module DetCohomology DetCohomology.Inclusion exteriorPower
open LanglandsSpectral LanglandsStatement.RankedDet

namespace LanglandsTheory

variable {R : Type u} [CommRing R] {M₀ M₁ N₀ N₁ L₀ L₁ X₀ X₁ : Type u} [AddCommGroup M₀]
  [AddCommGroup M₁] [AddCommGroup N₀] [AddCommGroup N₁] [AddCommGroup L₀] [AddCommGroup L₁]
  [AddCommGroup X₀] [AddCommGroup X₁] [Module R M₀] [Module R M₁] [Module R N₀] [Module R N₁]
  [Module R L₀] [Module R L₁] [Module R X₀] [Module R X₁]
  {d : M₀ →ₗ[R] M₁} {d' : N₀ →ₗ[R] N₁} {e' : L₀ →ₗ[R] L₁} {d'' : X₀ →ₗ[R] X₁}
  {I : Inclusion d d'} {I' : Inclusion d e'} {L : Inclusion d'' d'} {L' : Inclusion d'' e'}
  {J : Inclusion d'' d}
  {T T' W W' : Type u} [AddCommGroup T] [Module R T] [AddCommGroup T'] [Module R T']
  [AddCommGroup W] [Module R W] [AddCommGroup W'] [Module R W']
  (P : Classes I T) (P' : Classes I' T') (Pc : Classes L W) (Pc' : Classes L' W')
  {q : W →ₗ[R] T} {q' : W' →ₗ[R] T'}

include P Pc in
/-- A subcomplex between which and the largest the classes map onto the classes is included with
cokernel in degree zero. -/
theorem exists_inclusion_of_classes (j₀ : X₀ →ₗ[R] M₀) (j₁ : X₁ →ₗ[R] M₁)
    (hj : ∀ x, d (j₀ x) = j₁ (d'' x)) (hL₀ : ∀ x, L.i₀ x = I.i₀ (j₀ x))
    (hL₁ : ∀ x, L.i₁ x = I.i₁ (j₁ x)) (hqs : Function.Surjective q)
    (hq : ∀ (x : Submodule.comap d' (LinearMap.range L.i₁))
      (h : (x : N₀) ∈ Submodule.comap d' (LinearMap.range I.i₁)), P.cls ⟨x, h⟩ = q (Pc.cls x)) :
    ∃ J : Inclusion d'' d, J.i₀ = j₀ ∧ J.i₁ = j₁ := by
  refine ⟨{ i₀ := j₀
            i₁ := j₁
            comm := hj
            injective₀ := fun x y h => L.injective₀ (by rw [hL₀, hL₀, h])
            injective₁ := fun x y h => L.injective₁ (by rw [hL₁, hL₁, h])
            surjective₁ := fun y => ?_ }, rfl, rfl⟩
  obtain ⟨z, x, hzx⟩ := L.surjective₁ (I.i₁ y)
  have hx : x ∈ Submodule.comap d' (LinearMap.range I.i₁) :=
    ⟨y - j₁ z, by rw [map_sub, ← hL₁, hzx, add_sub_cancel_left]⟩
  obtain ⟨w, hw⟩ := hqs (P.cls ⟨x, hx⟩)
  obtain ⟨x', rfl⟩ := Pc.surjective w
  have hx' : (x' : N₀) ∈ Submodule.comap d' (LinearMap.range I.i₁) := by
    obtain ⟨z', hz'⟩ := x'.2
    exact ⟨j₁ z', (hL₁ z').symm.trans hz'⟩
  obtain ⟨m, hm⟩ := (P.ker (⟨x, hx⟩ - ⟨(x' : N₀), hx'⟩)).1 (by
    rw [map_sub, hq x' hx', hw, sub_self])
  obtain ⟨z', hz'⟩ := x'.2
  refine ⟨z + z', m, I.injective₁ ?_⟩
  simp only [map_add]
  rw [← hL₁, ← hL₁, ← I.comm, hm, hz', AddSubgroupClass.coe_sub, map_sub, hzx]
  abel

/-- Two systems of classes of one inclusion are identified by their maps. -/
theorem exists_classesEquiv (A : Classes I T) (B : Classes I W) :
    ∃ ε : T ≃ₗ[R] W, ∀ x, B.cls x = ε (A.cls x) := by
  obtain ⟨ε, hε⟩ := exists_equiv_of_ker_eq A.cls B.cls A.surjective B.surjective
    (Submodule.ext fun x => (A.ker x).trans (B.ker x).symm)
  exact ⟨ε, fun x => (hε x).symm⟩

/-- A basis of the kernel and a basis of the target of a surjection give one of the source. -/
theorem exists_basis_of_ker (hqs : Function.Surjective q) {n m : ℕ}
    (ξ : Basis (Fin m) R (LinearMap.ker q)) (β : Basis (Fin n) R T) :
    ∃ δ : Basis (Fin (m + n)) R W, (∀ i, δ (Fin.castAdd n i) = (ξ i : W)) ∧
      ∀ j, q (δ (Fin.natAdd m j)) = β j := by
  choose σ hσ using hqs
  let s : T →ₗ[R] W := β.constr R fun j => σ (β j)
  have hs : ∀ t, q (s t) = t := fun t => by
    refine LinearMap.congr_fun (f := q ∘ₗ s) (g := LinearMap.id) (β.ext fun j => ?_) t
    simp [s, hσ]
  let f : (LinearMap.ker q × T) →ₗ[R] W := (LinearMap.ker q).subtype.coprod s
  have hf : Function.Bijective f := by
    refine ⟨?_, fun w => ⟨(⟨w - s (q w), by simp [hs]⟩, q w), by simp [f]⟩⟩
    rintro ⟨⟨a, ha⟩, t⟩ ⟨⟨a', ha'⟩, t'⟩ h
    have h' : a + s t = a' + s t' := h
    obtain rfl : t = t' := by
      have := congrArg q h'
      rwa [map_add, map_add, LinearMap.mem_ker.1 ha, LinearMap.mem_ker.1 ha', zero_add, zero_add,
        hs, hs] at this
    exact Prod.ext (Subtype.ext (add_right_cancel h')) rfl
  refine ⟨((ξ.prod β).map (LinearEquiv.ofBijective f hf)).reindex finSumFinEquiv,
    fun i => ?_, fun j => ?_⟩
  · rw [Basis.reindex_apply, finSumFinEquiv_symm_apply_castAdd]
    simp [f]
  · rw [Basis.reindex_apply, finSumFinEquiv_symm_apply_natAdd]
    simp [f, hs]

/-- **The ratios at bases of the classes are carried by wedging**, once the classes between the
two subcomplexes have a basis. -/
theorem carriesWedge_ratioMap_of_basis
    (hL₀ : ∀ x, L.i₀ x = I.i₀ (J.i₀ x)) (hL₁ : ∀ x, L.i₁ x = I.i₁ (J.i₁ x))
    (hL₀' : ∀ x, L'.i₀ x = I'.i₀ (J.i₀ x)) (hL₁' : ∀ x, L'.i₁ x = I'.i₁ (J.i₁ x))
    (hq : ∀ (x : Submodule.comap d' (LinearMap.range L.i₁))
      (h : (x : N₀) ∈ Submodule.comap d' (LinearMap.range I.i₁)), P.cls ⟨x, h⟩ = q (Pc.cls x))
    (hq' : ∀ (x : Submodule.comap e' (LinearMap.range L'.i₁))
      (h : (x : L₀) ∈ Submodule.comap e' (LinearMap.range I'.i₁)), P'.cls ⟨x, h⟩ = q' (Pc'.cls x))
    (hqs : Function.Surjective q) (hqs' : Function.Surjective q')
    (ε : LinearMap.ker q ≃ₗ[R] LinearMap.ker q')
    (hε : ∀ x, (kerClasses P' Pc' hL₀' hL₁' hq').cls x =
      ε ((kerClasses P Pc hL₀ hL₁ hq).cls x))
    {n m : ℕ} (ξ : Basis (Fin m) R (LinearMap.ker q)) (a : Res d) (a'' : Res d'') (b : Res d')
    (b' : Res e') (β : Basis (Fin n) R T) (β' : Basis (Fin n) R T')
    (γ : Basis (Fin (n + m)) R W) (γ' : Basis (Fin (n + m)) R W') :
    CarriesWedge q q' ε (ratioMap P P' a b b' β β') (ratioMap Pc Pc' a'' b b' γ γ') := by
  obtain ⟨δ, hδ₁, hδ₂⟩ := exists_basis_of_ker hqs ξ β
  obtain ⟨δ', hδ₁', hδ₂'⟩ := exists_basis_of_ker hqs' (ξ.map ε) β'
  have h := carriesWedge_ratioMap P P' a b b' β β' Pc Pc' hL₀ hL₁ hL₀' hL₁' hq hq' ε hε ξ δ hδ₁
    hδ₂ δ' (fun i => (hδ₁' i).trans (by rw [Basis.map_apply])) hδ₂' a''
  rwa [ratioMap_change Pc Pc' a'' a'' b b b' b' _ γ _ γ', transition_self, transition_self,
    one_mul, one_smul] at h

section IsRatioAt

variable [Module.Finite R W] [Module.Projective R W] [Module.Finite R W'] [Module.Projective R W']
  [Module.Finite R T] [Module.Projective R T] [Module.Finite R T'] [Module.Projective R T']
  {n m : ℕ} (hqs : Function.Surjective q) (hqs' : Function.Surjective q')
  {ε : LinearMap.ker q ≃ₗ[R] LinearMap.ker q'}
  (hW : ∀ p, rankAtStalk (R := R) W p = n + m) (hW' : ∀ p, rankAtStalk (R := R) W' p = n + m)
  (hT : ∀ p, rankAtStalk (R := R) T p = n) (hT' : ∀ p, rankAtStalk (R := R) T' p = n)

include hqs' hW' hT' in
omit [Module.Finite R W] [Module.Projective R W] [Module.Finite R T] [Module.Projective R T] in
/-- Carrying by wedging commutes with multiples. -/
theorem carriesWedge_smul {φ : ⋀[R]^n T →ₗ[R] ⋀[R]^n T'}
    {ψ : ⋀[R]^(n + m) W →ₗ[R] ⋀[R]^(n + m) W'} (h : CarriesWedge q q' ε φ ψ) (c : R) :
    CarriesWedge q q' ε (c • φ) (c • ψ) := by
  intro x y w hxy
  obtain ⟨y₀, hy₀⟩ := exteriorPower.map_surjective hqs' (φ (exteriorPower.map n q x))
  rw [LinearMap.smul_apply, h x y₀ w hy₀.symm, ← map_smul]
  refine wedgeRight_eq_of_map_eq hqs' hW' hT' ?_ fun i => LinearMap.mem_ker.1 (ε (w i)).2
  rw [map_smul, hy₀, ← hxy, LinearMap.smul_apply]

include hqs hqs' hW hW' hT hT' in
/-- **A map corresponding to sections at the smaller inclusion does so when carried from one
corresponding to them at the larger.** -/
theorem isRatioAt_of_carriesWedge {a : Res d} {a'' : Res d''} {b : Res d'} {b' : Res e'}
    {β : Basis (Fin n) R T} {β' : Basis (Fin n) R T'}
    {γ : Basis (Fin (n + m)) R W} {γ' : Basis (Fin (n + m)) R W'}
    (hr : CarriesWedge q q' ε (ratioMap P P' a b b' β β') (ratioMap Pc Pc' a'' b b' γ γ'))
    (ω : detLine d') (ω' : detLine e') {φ : ⋀[R]^n T →ₗ[R] ⋀[R]^n T'}
    {ψ : ⋀[R]^(n + m) W →ₗ[R] ⋀[R]^(n + m) W'} (hc : CarriesWedge q q' ε φ ψ)
    (h : IsRatioAt P P' ω.1 ω'.1 φ) : IsRatioAt Pc Pc' ω.1 ω'.1 ψ := by
  refine isRatioAt_of_eq Pc Pc' a'' b b' γ γ' ω ω' ?_
  refine (existsUnique_carriesWedge_down hqs hqs' ε hW hW' hT hT' (ω.1 b • φ)).unique
    (carriesWedge_smul hqs' hW' hT' hc _) ?_
  rw [h a b b' β β']
  exact carriesWedge_smul hqs' hW' hT' hr _

include hqs hqs' hW hW' hT hT' in
/-- **A map corresponding to sections at the larger inclusion is what carries to one doing so at
the smaller.** -/
theorem isRatioAt_of_carriesWedge_down {a : Res d} {a'' : Res d''} {b : Res d'} {b' : Res e'}
    {β : Basis (Fin n) R T} {β' : Basis (Fin n) R T'}
    {γ : Basis (Fin (n + m)) R W} {γ' : Basis (Fin (n + m)) R W'}
    (hr : CarriesWedge q q' ε (ratioMap P P' a b b' β β') (ratioMap Pc Pc' a'' b b' γ γ'))
    (ω : detLine d') (ω' : detLine e') {φ : ⋀[R]^n T →ₗ[R] ⋀[R]^n T'}
    {ψ : ⋀[R]^(n + m) W →ₗ[R] ⋀[R]^(n + m) W'} (hc : CarriesWedge q q' ε φ ψ)
    (h : IsRatioAt Pc Pc' ω.1 ω'.1 ψ) : IsRatioAt P P' ω.1 ω'.1 φ := by
  refine isRatioAt_of_eq P P' a b b' β β' ω ω' ?_
  refine (existsUnique_carriesWedge_up hqs hqs' ε hW hW' hT hT' (ω.1 b • ψ)).unique
    (carriesWedge_smul hqs' hW' hT' hc _) ?_
  rw [h a'' b b' γ γ']
  exact carriesWedge_smul hqs' hW' hT' hr _

end IsRatioAt

end LanglandsTheory

end
