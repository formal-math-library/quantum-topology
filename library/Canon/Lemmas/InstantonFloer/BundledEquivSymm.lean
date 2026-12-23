/-
Equivalence of bundled cobordisms is symmetric.
-/
import Canon.AlgebraicTopology.InstantonFloer.Functor
import Canon.Lemmas.InstantonFloer.CobordismIso
import Canon.Lemmas.SymmetryType.OrthogonalGroup
import Canon.Lemmas.Topology.FiberBundle.PrincipalBundle

/-!
# Equivalence of bundled cobordisms is symmetric

Two bundled cobordisms are equivalent when a bundle map between them, defined and continuous
away from a finite set of the base, covers an isomorphism of the oriented cobordisms, commutes
with the action of the rotation group and matches the identifications of the end bundles.  Such
a map is bijective between the parts of the two bundles away from the finite set and its image,
and its inverse is continuous, so the relation is symmetric.

## Main statements

* `PrincipalBundle.eq_of_smul_eq_smul`: a point of a principal bundle is moved to the same point
  by one group element only.
* `PrincipalBundle.smul_eq_of_proj_eq`: in a local trivialization that carries the action to
  right multiplication, the group element that moves a point to another point of its fibre is
  read from the second coordinates.
* `InstantonFloer.BundledCobordism.Equiv.symm`: the relation
  `InstantonFloer.BundledCobordism.Equiv` is symmetric.
-/

open MulOpposite Set
open scoped Manifold

universe u

noncomputable section

namespace PrincipalBundle

variable {G : Type*} [Group G] [TopologicalSpace G] {B : Type*} [TopologicalSpace B]

/-- Two group elements that move a point of a principal bundle to the same point are equal. -/
theorem eq_of_smul_eq_smul (P : PrincipalBundle.{u} G B) {a b : G} {p : P.E}
    (h : op a • p = op b • p) : a = b := by
  have h1 : op (a * b⁻¹) • p = p := by
    rw [op_mul, mul_smul, h, ← mul_smul, ← op_mul, mul_inv_cancel, op_one, one_smul]
  exact mul_inv_eq_one.mp (P.eq_one_of_smul_eq h1)

/-- In a local trivialization `e` of a principal bundle that carries the action to right
multiplication, a point `p` over the base set is moved to a point `q` of its fibre by the group
element `(e p).2⁻¹ * (e q).2`. -/
theorem smul_eq_of_proj_eq (P : PrincipalBundle.{u} G B) {e : Bundle.Trivialization G P.proj}
    (he : ∀ p ∈ e.source, ∀ g : G, (e (op g • p)).2 = (e p).2 * g) {p q : P.E}
    (hp : p ∈ e.source) (h : P.proj p = P.proj q) : op ((e p).2⁻¹ * (e q).2) • p = q := by
  have hb : P.proj p ∈ e.baseSet := e.mem_source.mp hp
  have hq : q ∈ e.source := e.mem_source.mpr (h ▸ hb)
  have hgp : op ((e p).2⁻¹ * (e q).2) • p ∈ e.source :=
    e.mem_source.mpr (by rw [P.proj_smul]; exact hb)
  refine e.injOn hgp hq ?_
  change e (op ((e p).2⁻¹ * (e q).2) • p) = e q
  refine Prod.ext ?_ ?_
  · rw [e.coe_fst hgp, e.coe_fst hq, P.proj_smul, h]
  · rw [he p hp, mul_inv_cancel_left]

end PrincipalBundle

namespace InstantonFloer

variable {X₁ X₀ : BundledThreeManifold}

/-- **Equivalence of bundled cobordisms is symmetric.**  A bundle map that covers a
diffeomorphism `ψ` of the base, away from a finite set `x`, and commutes with the action of the
rotation group is bijective between the parts over the complement of `x` and of `ψ(x)`, and its
inverse is again continuous: in local trivializations it is `(w, g) ↦ (ψ⁻¹ w, h(ψ⁻¹ w)⁻¹ g)` for
a continuous map `h` into the rotation group. -/
theorem BundledCobordism.Equiv.symm {c c' : BundledCobordism X₁ X₀} (h : c.Equiv c') :
    c'.Equiv c := by
  classical
  obtain ⟨ψ, x, hx, hb, Ψ, hc, hp, hg, hΦ⟩ := h
  have : IsTopologicalGroup SO3 := Matrix.isTopologicalGroup_specialOrthogonalGroup 3
  -- the finite set `ψ(x)`, which does not meet the boundary
  set x' : Set c'.W := ψ.toDiffeomorph '' x
  have hmem : ∀ w' : c'.W, w' ∉ x' → ψ.toDiffeomorph.symm w' ∉ x := fun w' hw' hw =>
    hw' ⟨_, hw, ψ.toDiffeomorph.apply_symm_apply w'⟩
  have hb' : Disjoint x' ((𝓡∂ (3 + 1)).boundary c'.W) := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨w, hw, rfl⟩ hwb
    rw [← c'.range_incl] at hwb
    obtain ⟨y, hy⟩ := hwb
    refine Set.disjoint_left.1 hb hw ?_
    rw [← c.range_incl]
    exact ⟨y, ψ.toDiffeomorph.injective ((ψ.comp_incl y).trans hy)⟩
  -- a point of the bundle of `c` over `ψ⁻¹ (proj p')`, for every point `p'` of the bundle of `c'`
  have hlift : ∀ p' : c'.P.E, ∃ p : c.P.E,
      c.P.proj p = ψ.toDiffeomorph.symm (c'.P.proj p') := fun p' => c.P.surjective_proj _
  choose lift hlift using hlift
  have hlx : ∀ p' : c'.P.E, c'.P.proj p' ∉ x' → c.P.proj (lift p') ∉ x := fun p' hp' => by
    rw [hlift]
    exact hmem _ hp'
  -- the inverse map: the chosen point, moved by the rotation that carries its image to `p'`
  set Ψ' : c'.P.E → c.P.E := fun p' =>
    if h : ∃ g : SO3, op g • Ψ (lift p') = p' then op h.choose • lift p' else lift p'
  -- away from `ψ(x)` it does not depend on the chosen point
  have key : ∀ p' : c'.P.E, c'.P.proj p' ∉ x' → ∀ (p : c.P.E) (g : SO3),
      c.P.proj p = ψ.toDiffeomorph.symm (c'.P.proj p') → op g • Ψ p = p' →
      Ψ' p' = op g • p := by
    intro p' hp' p g hproj hgp
    obtain ⟨k, hk⟩ := c.P.exists_smul_eq ((hlift p').trans hproj.symm)
    have hex : ∃ g₀ : SO3, op g₀ • Ψ (lift p') = p' :=
      ⟨k * g, by rw [op_mul, mul_smul, ← hg k _ (hlx p' hp'), hk, hgp]⟩
    have h0 : op hex.choose • Ψ (lift p') = op (k * g) • Ψ (lift p') := by
      rw [hex.choose_spec, op_mul, mul_smul, ← hg k _ (hlx p' hp'), hk, hgp]
    show (if h : ∃ g : SO3, op g • Ψ (lift p') = p' then op h.choose • lift p' else lift p') =
      op g • p
    rw [dif_pos hex, c'.P.eq_of_smul_eq_smul h0, op_mul, mul_smul, hk]
  have hex' : ∀ p' : c'.P.E, c'.P.proj p' ∉ x' → ∃ g : SO3, op g • Ψ (lift p') = p' := by
    intro p' hp'
    refine c'.P.exists_smul_eq ?_
    rw [hp _ (hlx p' hp'), hlift, ψ.toDiffeomorph.apply_symm_apply]
  refine ⟨ψ.symm, x', hx.image _, hb', Ψ', ?_, fun p' hp' => ?_, fun a p' hp' => ?_, fun q => ?_⟩
  · -- continuity, in two local trivializations
    intro p'₀ hp'₀
    have hw'₀ : c'.P.proj p'₀ ∉ x' := hp'₀
    obtain ⟨e, hw₀, he⟩ := c.P.exists_trivialization (ψ.toDiffeomorph.symm (c'.P.proj p'₀))
    obtain ⟨e', hw'₀e, he'⟩ := c'.P.exists_trivialization (c'.P.proj p'₀)
    -- the local section of the bundle of `c`, carried to the base of `c'`
    set s : c'.P.E → c.P.E := fun p' =>
      e.toOpenPartialHomeomorph.symm (ψ.toDiffeomorph.symm (c'.P.proj p'), 1)
    set γ : c'.P.E → SO3 := fun p' => (e' (Ψ (s p'))).2⁻¹ * (e' p').2
    set U : Set c'.P.E := c'.P.proj ⁻¹' (x'ᶜ ∩ e'.baseSet ∩
      ψ.toDiffeomorph.symm ⁻¹' e.baseSet)
    have hψc : Continuous ψ.toDiffeomorph.symm := ψ.toDiffeomorph.symm.continuous
    have hUopen : IsOpen U :=
      (((hx.image _).isClosed.isOpen_compl.inter e'.open_baseSet).inter
        (e.open_baseSet.preimage hψc)).preimage c'.P.continuous_proj
    have hproj_s : ∀ p' ∈ U, c.P.proj (s p') = ψ.toDiffeomorph.symm (c'.P.proj p') :=
      fun p' hp' => e.proj_symm_apply' hp'.2
    have hsx : ∀ p' ∈ U, c.P.proj (s p') ∉ x := fun p' hp' => by
      rw [hproj_s p' hp']
      exact hmem _ hp'.1.1
    have hsrc : ∀ p' ∈ U, Ψ (s p') ∈ e'.source := fun p' hp' =>
      e'.mem_source.mpr (by
        rw [hp _ (hsx p' hp'), hproj_s p' hp', ψ.toDiffeomorph.apply_symm_apply]
        exact hp'.1.2)
    have hsrc' : ∀ p' ∈ U, p' ∈ e'.source := fun p' hp' => e'.mem_source.mpr hp'.1.2
    have hΨ'eq : ∀ p' ∈ U, Ψ' p' = op (γ p') • s p' := by
      intro p' hp'
      refine key p' hp'.1.1 (s p') (γ p') (hproj_s p' hp') ?_
      refine c'.P.smul_eq_of_proj_eq he' (hsrc p' hp') ?_
      rw [hp _ (hsx p' hp'), hproj_s p' hp', ψ.toDiffeomorph.apply_symm_apply]
    have hscont : ContinuousOn s U := by
      refine e.toOpenPartialHomeomorph.continuousOn_symm.comp
        (((hψc.comp c'.P.continuous_proj).prodMk continuous_const).continuousOn) ?_
      intro p' hp'
      exact e.mem_target.mpr hp'.2
    have hγcont : ContinuousOn γ U := by
      have he'cont : ContinuousOn (fun p : c'.P.E => e' p) e'.source :=
        e'.toOpenPartialHomeomorph.continuousOn
      have h1 : ContinuousOn (fun p' => e' (Ψ (s p'))) U :=
        he'cont.comp (hc.comp hscont fun p' hp' => hsx p' hp') fun p' hp' => hsrc p' hp'
      have h2 : ContinuousOn (fun p' => e' p') U := he'cont.mono fun p' hp' => hsrc' p' hp'
      exact (continuous_snd.comp_continuousOn h1).inv.mul (continuous_snd.comp_continuousOn h2)
    have hcont : ContinuousOn (fun p' => op (γ p') • s p') U :=
      (continuous_op.comp_continuousOn hγcont).smul hscont
    have hp'₀U : p'₀ ∈ U := ⟨⟨hw'₀, hw'₀e⟩, hw₀⟩
    exact ((hcont.congr hΨ'eq).continuousAt (hUopen.mem_nhds hp'₀U)).continuousWithinAt
  · -- the inverse covers `ψ⁻¹`
    obtain ⟨g, hg'⟩ := hex' p' hp'
    rw [key p' hp' (lift p') g (hlift p') hg', c.P.proj_smul, hlift]
    rfl
  · -- the inverse commutes with the rotations
    obtain ⟨g, hg'⟩ := hex' p' hp'
    have hp'' : c'.P.proj (op a • p') ∉ x' := by
      rw [c'.P.proj_smul]
      exact hp'
    rw [key (op a • p') hp'' (lift p') (g * a) (by rw [c'.P.proj_smul]; exact hlift p')
      (by rw [op_mul, mul_smul, hg']), key p' hp' (lift p') g (hlift p') hg', op_mul, mul_smul]
  · -- the inverse matches the identifications of the end bundles
    have hq : c'.P.proj (c'.Φ q) ∉ x' := fun hq =>
      Set.disjoint_left.1 hb' hq (by
        rw [c'.proj_Φ, ← c'.range_incl]
        exact mem_range_self _)
    rw [key (c'.Φ q) hq (c.Φ q) 1
      (by rw [c.proj_Φ, c'.proj_Φ, ← ψ.comp_incl, ψ.toDiffeomorph.symm_apply_apply])
      (by rw [op_one, one_smul, hΦ]), op_one, one_smul]

end InstantonFloer
