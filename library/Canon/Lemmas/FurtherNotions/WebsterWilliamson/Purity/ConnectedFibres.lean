import Canon.Lemmas.MicrolocalSheaf.Derived.StalkGerm
import Mathlib.Topology.Connected.Clopen

/-!
# Inverse images along maps with connected fibres

For an open surjective map with connected fibres the direct image of the inverse image of a sheaf is
the sheaf itself. So the inverse image of sheaves is fully faithful.

## Main result

* `FurtherNotions.WebsterWilliamson.isIso_unit_of_isPreconnected`
-/

universe u

open CategoryTheory TopologicalSpace TopCat TopCat.Sheaf TopCat.Sheaf.Microlocal Topology Opposite

namespace FurtherNotions.WebsterWilliamson

variable {K : Type u} [Field K] {X Y : TopCat.{u}} (f : X ⟶ Y) (F : Y.Sheaf (ModuleCat.{u} K))

/-- The zeros of a section of an inverse image are, near every point, the preimage of the zeros of a
section. -/
theorem exists_germ_eq_zero_iff {W : Opens X}
    (t : ((TopCat.Sheaf.pullback (ModuleCat.{u} K) f).obj F).presheaf.obj (op W)) {x : X}
    (hx : x ∈ W) : ∃ N ≤ W, x ∈ N ∧ ∃ p : Y → Prop, ∀ (x' : X) (_ : x' ∈ N) (h : x' ∈ W),
      ((TopCat.Sheaf.pullback (ModuleCat.{u} K) f).obj F).presheaf.germ W x' h t = 0 ↔
        p (f x') := by
  let G := (TopCat.Sheaf.pullback (ModuleCat.{u} K) f).obj F
  let η := (pullbackPushforwardAdjunction (ModuleCat.{u} K) f).unit.app F
  have hi (x' : X) : Function.Bijective (pullbackStalkHom f F x') :=
    have := isIso_pullbackStalkHom f F x'
    ConcreteCategory.bijective_of_isIso (pullbackStalkHom f F x')
  obtain ⟨c, hc⟩ := (hi x).2 (G.presheaf.germ W x hx t)
  obtain ⟨V, hV, s, rfl⟩ := F.presheaf.exists_germ_eq c
  have hg (x' : X) (hV : f x' ∈ V) :=
    ConcreteCategory.congr_hom (germ_stalkTranspose η.hom x' V hV) s
  obtain ⟨N, hxN, i, j, h⟩ := G.presheaf.germ_eq x hx hV t _ (hc.symm.trans (hg x hV))
  refine ⟨N, i.le, hxN, fun y ↦ ∀ hy : y ∈ V, F.presheaf.germ V y hy s = 0, fun x' hx' h' ↦ ?_⟩
  have hV' : f x' ∈ V := j.le hx'
  have h₁ : G.presheaf.germ W x' h' t = pullbackStalkHom f F x' (F.presheaf.germ V (f x') hV' s) :=
    (G.presheaf.germ_res_apply i x' hx' t).symm.trans ((congrArg _ h).trans
      ((G.presheaf.germ_res_apply j x' hx' _).trans (hg x' hV').symm))
  change G.presheaf.germ W x' h' t = 0 ↔ _
  rw [h₁]
  exact ⟨fun h _ ↦ (hi x').1 (h.trans (map_zero (pullbackStalkHom f F x').hom).symm),
    fun h ↦ (congrArg _ (h hV')).trans (map_zero (pullbackStalkHom f F x').hom)⟩

/-- A section of an inverse image that vanishes at a point vanishes at all points of a connected
fibre. -/
theorem germ_eq_zero_of_isPreconnected {W : Opens X}
    (t : ((TopCat.Sheaf.pullback (ModuleCat.{u} K) f).obj F).presheaf.obj (op W)) {x x' : X}
    (hx : x ∈ W) (hx' : x' ∈ W) (h : f x' = f x) (hc : IsPreconnected (f ⁻¹' {f x}))
    (hW : f ⁻¹' {f x} ⊆ W)
    (h₀ : ((TopCat.Sheaf.pullback (ModuleCat.{u} K) f).obj F).presheaf.germ W x hx t = 0) :
    ((TopCat.Sheaf.pullback (ModuleCat.{u} K) f).obj F).presheaf.germ W x' hx' t = 0 := by
  let z (a : X) : Prop := ∀ ha : a ∈ W,
    ((TopCat.Sheaf.pullback (ModuleCat.{u} K) f).obj F).presheaf.germ W a ha t = 0
  have key : z x ↔ z x' := by
    refine hc.induction₂ (fun a b ↦ z a ↔ z b) (fun a ha ↦ ?_) (fun _ _ _ _ _ _ ↦ Iff.trans)
      (fun _ _ _ _ ↦ Iff.symm) rfl h
    obtain ⟨N, hN, haN, p, hp⟩ := exists_germ_eq_zero_iff f F t (hW ha)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (N.isOpen.mem_nhds haN)]
      with b hb hbN
    have hz (c : X) (hc : c ∈ N) : z c ↔ p (f c) :=
      ⟨fun h ↦ (hp c hc (hN hc)).1 (h _), fun h _ ↦ (hp c hc _).2 h⟩
    rw [hz a haN, hz b hbN, show f a = f x from ha, show f b = f x from hb]
  exact key.1 (fun _ ↦ h₀) hx'

variable {f} in
/-- The unit of inverse and direct image is invertible for an open surjective map with connected
fibres. -/
theorem isIso_unit_of_isPreconnected (ho : IsOpenMap f) (hs : Function.Surjective f)
    (hc : ∀ y, IsPreconnected (f ⁻¹' {y})) :
    IsIso ((pullbackPushforwardAdjunction (ModuleCat.{u} K) f).unit.app F) := by
  let G := (TopCat.Sheaf.pullback (ModuleCat.{u} K) f).obj F
  let η := (pullbackPushforwardAdjunction (ModuleCat.{u} K) f).unit.app F
  have (y : Y) : IsIso ((Presheaf.stalkFunctor _ y).map η.hom) := by
    obtain ⟨x, rfl⟩ := hs y
    have hi : Function.Bijective (pullbackStalkHom f F x) :=
      have := isIso_pullbackStalkHom f F x
      ConcreteCategory.bijective_of_isIso (pullbackStalkHom f F x)
    have hv : Function.Injective (Presheaf.stalkPushforward _ f G.presheaf x) := by
      refine (injective_iff_map_eq_zero (Presheaf.stalkPushforward _ f G.presheaf x).hom).2
        fun a ha ↦ ?_
      obtain ⟨U, hU, t, rfl⟩ := Presheaf.exists_germ_eq _ a
      have h₀ : G.presheaf.germ ((Opens.map f).obj U) x hU t = 0 :=
        (ConcreteCategory.congr_hom
          (Presheaf.stalkPushforward_germ _ f G.presheaf U x hU) t).symm.trans ha
      obtain ⟨N, hxN, i, _, h⟩ := G.presheaf.germ_eq x hU hU t 0
        (h₀.trans (map_zero (G.presheaf.germ ((Opens.map f).obj U) x hU).hom).symm)
      let V : Opens Y := ⟨f '' N, ho _ N.isOpen⟩
      have hV : V ≤ U := by
        rintro _ ⟨b, hb, rfl⟩
        exact i.le hb
      let P := (Presheaf.pushforward _ f).obj G.presheaf
      have ht : P.map (homOfLE hV).op t = 0 := by
        refine Presheaf.section_ext G _ _ _ fun b hb ↦ ?_
        obtain ⟨c, hcN, hbc⟩ := hb
        have hcU : f c ∈ U := i.le hcN
        have hc₀ : G.presheaf.germ ((Opens.map f).obj U) c hcU t = 0 :=
          (G.presheaf.germ_res_apply i c hcN t).symm.trans ((congrArg _ h).trans
            ((congrArg _ (map_zero _)).trans (map_zero (G.presheaf.germ N c hcN).hom)))
        have hU' (e : X) (he : f e = f c) : f e ∈ U := he ▸ hcU
        have hb₀ := germ_eq_zero_of_isPreconnected f F t hcU (hU' b hbc.symm) hbc.symm (hc (f c))
          hU' hc₀
        exact (G.presheaf.germ_res_apply ((Opens.map f).map (homOfLE hV)) b _ t).trans
          (hb₀.trans (map_zero (G.presheaf.germ _ b _).hom).symm)
      have := P.germ_res_apply (homOfLE hV) (f x) ⟨x, hxN, rfl⟩ t
      rw [ht] at this
      exact this.symm.trans (map_zero (P.germ V (f x) ⟨x, hxN, rfl⟩).hom)
    have huv (a) : Presheaf.stalkPushforward _ f G.presheaf x
        ((Presheaf.stalkFunctor _ (f x)).map η.hom a) = pullbackStalkHom f F x a := rfl
    refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨fun a b hab ↦ hi.1 ?_, fun a ↦ ?_⟩
    · exact congrArg (Presheaf.stalkPushforward _ f G.presheaf x) hab
    · exact (hi.2 (Presheaf.stalkPushforward _ f G.presheaf x a)).imp fun b hb ↦ hv hb
  exact Presheaf.isIso_of_stalkFunctor_map_iso η

end FurtherNotions.WebsterWilliamson
