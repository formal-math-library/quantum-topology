import Canon.FurtherTheory.StolzTeichner.Twist
import Canon.Lemmas.FurtherTheory.StolzTeichner.EmptyLocus
import Canon.Lemmas.FurtherTheory.StolzTeichner.GluingUnique

/-!
# The composition of bordisms over a manifold

## Main results

* `FurtherTheory.Bordism.Over.exists_gluing`: bordisms over a manifold can be glued.
* `FurtherTheory.Bordism.Over.Gluing.existsUnique_map`: two bordisms that are glued from the same
  bordisms are isomorphic by exactly one compatible map.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.Bordism

open CSManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  [SecondCountableTopology X] {M N S : CSManifold.{0}}

/-- A morphism whose germ is compatible with maps to `X` is so on a neighbourhood. -/
theorem _root_.FurtherTheory.CSManifold.Germ.IsOver.exists_comp_eq {A : Set M.space}
    {B : Set N.space} {κ : {κ : LocalHom M N // A ⊆ κ.domain ∧ κ.image A ⊆ B}}
    {v' : M.SmoothMap I X} {v : N.SmoothMap I X}
    (h : Germ.IsOver (Quot.mk _ κ : Germ A B) v' v) :
    ∃ U : Opens M.space, A ⊆ U ∧ ∀ W ≤ U, ∃ hW : W ≤ κ.1.domain,
      v.comp (κ.1.map.comp (M.inclusion hW)) = v'.comp (M.incl W) := by
  obtain ⟨U, h, hA, e⟩ := Germ.isOver_mk_iff.1 h
  refine ⟨U, hA, fun W hW => ⟨hW.trans h, ?_⟩⟩
  rw [← CSManifold.inclusion_comp_inclusion hW h, ← Hom.comp_assoc, ← SmoothMap.comp_comp, e,
    SmoothMap.comp_comp, incl_comp_inclusion]

/-- Smooth maps to `X` on two supermanifolds with morphisms to `M` come from a smooth map on `M` if
the functions that they pull back come from exactly one function each. -/
theorem _root_.FurtherTheory.CSManifold.exists_smoothMap_of_function {A B M : CSManifold.{0}}
    {a : Hom A M} {b : Hom B M} {v₁ : A.SmoothMap I X} {v₂ : B.SmoothMap I X}
    (h : ∀ x, ∃! s : M.functions ⊤, a.onGlobal s = v₁.pullback x ∧ b.onGlobal s = v₂.pullback x) :
    ∃ v : M.SmoothMap I X, v.comp a = v₁ ∧ v.comp b = v₂ := by
  choose F hF hu using h
  have hr {L L' : CSManifold.{0}} (f : Hom L L') (r : ℝ) :=
    (f.onGlobal.toAlgHom.restrictScalars ℝ).commutes r
  have hp {L : CSManifold.{0}} (f : Hom L M) (v : L.SmoothMap I X) {x}
      (e : f.onGlobal (F x) = v.pullback x) :
      f.onGlobal ((M.functions ⊤).parity (F x)) = v.pullback x :=
    (f.onGlobal.map_parity _).trans ((congrArg (L.functions ⊤).parity e).trans
      (v.parity_pullback x))
  refine ⟨{
    pullback :=
      { toFun := F
        map_one' := (hu 1 1 ⟨by simp only [map_one], by simp only [map_one]⟩).symm
        map_mul' := fun x y => (hu _ _ ⟨by simp only [map_mul, (hF x).1, (hF y).1],
          by simp only [map_mul, (hF x).2, (hF y).2]⟩).symm
        map_zero' := (hu 0 0 ⟨by simp only [map_zero], by simp only [map_zero]⟩).symm
        map_add' := fun x y => (hu _ _ ⟨by simp only [map_add, (hF x).1, (hF y).1],
          by simp only [map_add, (hF x).2, (hF y).2]⟩).symm
        commutes' := fun r => (hu _ _ ⟨(hr _ r).trans (v₁.pullback.commutes r).symm,
          (hr _ r).trans (v₂.pullback.commutes r).symm⟩).symm }
    parity_pullback := fun x => hu x _ ⟨hp _ v₁ (hF x).1, hp _ v₂ (hF x).2⟩ },
    SmoothMap.ext (AlgHom.ext fun x => (hF x).1), SmoothMap.ext (AlgHom.ext fun x => (hF x).2)⟩

/-- Smooth maps of two surfaces to a manifold that agree on the collar in the middle are glued to a
smooth map of the glued surface. -/
theorem IsPasted.exists_smoothMap {Y₀ Y₁ Y₂ : Collar S} {B₁ : Bordism Y₀ Y₁} {B₂ : Bordism Y₁ Y₂}
    {M : EuclideanFamily S} {φ : LocalHom B₁.surface.total M.total}
    {ψ : LocalHom B₂.surface.total M.total} {N : Opens Y₁.total.space} (h : IsPasted B₁ B₂ φ ψ N)
    {v₁ : B₁.surface.total.SmoothMap I X} {v₂ : B₂.surface.total.SmoothMap I X}
    (hv : ∀ (h : N ≤ B₁.target.domain) (h' : N ≤ B₂.source.domain),
      v₁.comp (B₁.target.map.comp (Y₁.total.inclusion h)) =
        v₂.comp (B₂.source.map.comp (Y₁.total.inclusion h'))) :
    ∃ v : M.total.SmoothMap I X, v.comp φ.map = v₁.comp (B₁.surface.total.incl φ.domain) ∧
      v.comp ψ.map = v₂.comp (B₂.surface.total.incl ψ.domain) :=
  exists_smoothMap_of_function fun x => h.existsUnique_function (v₁.pullback x) (v₂.pullback x)
    fun h h' => congrArg (fun v => v.pullback x) (hv h h')

namespace Over

/-- **Bordisms over a manifold can be glued.** -/
theorem exists_gluing {A₀ A₁ A₂ : Collar.Over I X S} (B₁ : Over A₀ A₁) (B₂ : Over A₁ A₂) :
    ∃ B : Over A₀ A₂, Nonempty (Gluing B₁ B₂ B) := by
  obtain ⟨U₁, hU₁, h₁⟩ := B₁.isOver_outgoing.exists_comp_eq
  obtain ⟨U₂, hU₂, h₂⟩ := B₂.isOver_incoming.exists_comp_eq
  obtain ⟨M, φ, ψ, N, hN, h⟩ := exists_isPasted B₁.toBordism B₂.toBordism (V := U₁ ⊓ U₂)
    (subset_inter hU₁ hU₂)
  obtain ⟨v, hv₁, hv₂⟩ := h.exists_smoothMap (v₁ := B₁.toTarget) (v₂ := B₂.toTarget)
    fun _ _ => (h₁ N (hN.trans inf_le_left)).2.trans (h₂ N (hN.trans inf_le_right)).2.symm
  have g₁ : h.inl.IsOver B₁.toTarget v := ⟨_, rfl, hv₁⟩
  have g₂ : h.inr.IsOver B₂.toTarget v := ⟨_, rfl, hv₂⟩
  exact ⟨⟨h.bordism, v, h.isGluing.2.1.1 ▸ g₁.comp B₁.isOver_incoming,
    h.isGluing.2.1.2.1 ▸ g₂.comp B₂.isOver_outgoing⟩, ⟨_, _, h.isGluing, g₁, g₂⟩⟩

end Over

/-- A germ is compatible with maps to `X` if it is so near each point. -/
theorem _root_.FurtherTheory.CSManifold.Germ.isOver_of_forall {B : Set M.space} {C : Set N.space}
    {χ : {χ : LocalHom M N // B ⊆ χ.domain ∧ χ.image B ⊆ C}} {v' : M.SmoothMap I X}
    {v : N.SmoothMap I X} (h : ∀ x ∈ B, ∃ (O : Opens M.space) (hO : O ≤ χ.1.domain), x ∈ O ∧
      v.comp (χ.1.map.comp (M.inclusion hO)) = v'.comp (M.incl O)) :
    Germ.IsOver (Quot.mk _ χ : Germ B C) v' v := by
  choose O hO hx e using h
  let U : Opens M.space := ⨆ x : B, O x.1 x.2
  have hU : U ≤ χ.1.domain := iSup_le fun x => hO x.1 x.2
  refine Germ.isOver_mk_iff.2 ⟨U, hU, fun x hxB => Opens.mem_iSup.2 ⟨⟨x, hxB⟩, hx x hxB⟩,
    SmoothMap.ext (AlgHom.ext fun c => eq_of_onGlobal_inclusion fun x => ?_)⟩
  have key : (v.comp (χ.1.map.comp (M.inclusion hU))).comp (M.inclusion (le_iSup _ x)) =
      (v'.comp (M.incl U)).comp (M.inclusion (le_iSup (fun x : B => O x.1 x.2) x)) := by
    rw [SmoothMap.comp_comp, SmoothMap.comp_comp, Hom.comp_assoc,
      CSManifold.inclusion_comp_inclusion, incl_comp_inclusion, e]
  exact congrArg (fun v => v.pullback c) key

/-- A germ is compatible with maps to `X` if it is so after two isometric germs whose images cover
its domain. -/
theorem _root_.FurtherTheory.CSManifold.Germ.isOver_of_cover {Y₁ Y₂ Y : EuclideanFamily S}
    {A₁ : Set Y₁.total.space} {A₂ : Set Y₂.total.space} {B : Set Y.total.space} {C : Set N.space}
    {g₁ : Germ A₁ B} {g₂ : Germ A₂ B} (h₁ : EuclideanFamily.IsIsometricGerm (.id S) Y₁ Y g₁)
    (h₂ : EuclideanFamily.IsIsometricGerm (.id S) Y₂ Y g₂)
    (h : ∀ b, b ∈ range g₁.toFun ∨ b ∈ range g₂.toFun) {φ : Germ B C}
    {v₁ : Y₁.total.SmoothMap I X} {v₂ : Y₂.total.SmoothMap I X} {v' : Y.total.SmoothMap I X}
    {v : N.SmoothMap I X} (o₁ : g₁.IsOver v₁ v') (o₂ : g₂.IsOver v₂ v')
    (e₁ : (φ.comp g₁).IsOver v₁ v) (e₂ : (φ.comp g₂).IsOver v₂ v) : φ.IsOver v' v := by
  obtain ⟨χ, rfl⟩ := Quot.exists_rep φ
  have key {Y' : EuclideanFamily S} {A : Set Y'.total.space} {g : Germ A B}
      (hg : EuclideanFamily.IsIsometricGerm (.id S) Y' Y g) {u : Y'.total.SmoothMap I X}
      (o : g.IsOver u v') (e : (Germ.comp (Quot.mk _ χ : Germ B C) g).IsOver u v) {x : B}
      (hx : x ∈ range g.toFun) : ∃ (O : Opens Y.total.space) (hO : O ≤ χ.1.domain), x.1 ∈ O ∧
        v.comp (χ.1.map.comp (Y.total.inclusion hO)) = v'.comp (Y.total.incl O) := by
    obtain ⟨κ, rfl, hκ⟩ := hg
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨U, hAU, hU⟩ := o.exists_comp_eq
    obtain ⟨U', hAU', hU'⟩ := Germ.IsOver.exists_comp_eq e
    obtain ⟨hW, eW⟩ := hU (U ⊓ U') inf_le_left
    obtain ⟨hW', eW'⟩ := hU' (U ⊓ U') inf_le_right
    obtain ⟨O, σ, hO, hσ⟩ := hκ.exists_section hW ⟨hAU a.2, hAU' a.2⟩
    obtain ⟨h, eh⟩ := LocalHom.exists_eq_comp_section hσ hW'
    refine ⟨O, h, hO, ?_⟩
    rw [eh, ← hσ, ← v.comp_comp, ← v'.comp_comp, eW, eW']
  exact Germ.isOver_of_forall fun x hx => (h ⟨x, hx⟩).elim (key h₁ o₁ e₁) (key h₂ o₂ e₂)

namespace Over

/-- **Glued bordisms over a manifold are unique**: between two bordisms that are glued from the same
bordisms there is exactly one map that is compatible with the maps of these. -/
theorem Gluing.existsUnique_map {A₀ A₁ A₂ : Collar.Over I X S} {B₁ : Over A₀ A₁} {B₂ : Over A₁ A₂}
    {B B' : Over A₀ A₂} (g : Gluing B₁ B₂ B) (g' : Gluing B₁ B₂ B') :
    ∃! φ : Map (.id S) B B', φ.onSurface.comp g.first = g'.first ∧
      φ.onSurface.comp g.second = g'.second := by
  obtain ⟨φ, ⟨h₀, h₂⟩, e₁, e₂⟩ := g.isGluing.exists_map g'.isGluing
  have hb := g.isGluing.bijective g'.isGluing e₁ e₂
  have hp := φ.isIsometric.proj_toFun
  refine ⟨⟨φ, ⟨h₀ ▸ Germ.isFibrewise_id _ _, h₂ ▸ Germ.isFibrewise_id _ _, fun s =>
    ⟨fun x hx => (hp x).trans hx, hb.1.injOn, fun y hy => ?_⟩⟩, ?_⟩, ⟨e₁, e₂⟩, fun ψ hψ => ?_⟩
  · obtain ⟨x, rfl⟩ := hb.2 y
    exact ⟨x, (hp x).symm.trans hy, rfl⟩
  · exact Germ.isOver_of_cover g.isGluing.1.1 g.isGluing.1.2 g.isGluing.cover g.isOver_first
      g.isOver_second (e₁ ▸ g'.isOver_first) (e₂ ▸ g'.isOver_second)
  · obtain ⟨ψ, _, _⟩ := ψ
    obtain rfl := (g.isGluing.existsUnique_map g'.isGluing).unique hψ ⟨e₁, e₂⟩
    rfl

end Over

end FurtherTheory.Bordism

end
