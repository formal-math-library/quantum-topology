import Canon.Lemmas.FurtherNotions.FilteredAlgebras.SiftedProducts

/-!
# Sifted colimits of functors to spaces that keep products

Colimits of functors to spaces are formed value by value, and sifted ones commute with finite
products.  So a sifted colimit of functors that take some edges out of an object to a product takes
them to a product.  A colimit of objects of a full subcategory that lies in the subcategory is also
the colimit there.

See more: Lurie, *Higher topos theory*, Section 5.5.8.

## Main results

* `FurtherNotions.isColimitCocone_comp_of_isFullInclusion`: colimits in full subcategories.
* `FurtherNotions.isHomotopyProduct_map_of_isColimitCocone`: products of values of a sifted colimit.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits SSet
  InfinityCat InfinityCat.DiscreteDiagram DerivedGeometry

noncomputable section

namespace FurtherNotions

attribute [local instance] SSet.quasicategory_infinityCategoryOfSpaces

/-- A colimit of a diagram in a full subcategory whose apex lies there is one in the subcategory. -/
theorem exists_isColimitCocone_of_isFullInclusion {A K X : SSet.{u}} [Quasicategory A]
    [Quasicategory X] {i : A ⟶ X} (hi : IsFullInclusion i) {p : K ⟶ A} {y : A _⦋0⦌}
    {c : K ⊗ Δ[1] ⟶ X} (hc : InfinityCat.IsColimitCocone c (i.app _ y)) (h₀ : ι₀ ≫ c = p ≫ i) :
    ∃ h : K ⊗ Δ[1] ⟶ A, ι₀ ≫ h = p ∧ h ≫ i = c ∧ InfinityCat.IsColimitCocone h y := by
  obtain ⟨c', rfl, hy⟩ := exists_coconeCylinder_eq (p := p ≫ i) c (i.app _ y) h₀ hc.1
  rw [← hy] at hc
  obtain ⟨d, rfl, rfl, hd⟩ := hi.exists_isColimitCocone p hc.sset hy.symm
  exact ⟨coconeCylinder d, ι₀_coconeCylinder d, (coconeCylinder_coconeSpaceMap i p d).symm,
    isColimitCocone_of_sset hd⟩

/-- A full inclusion preserves a colimit if the diagram has a colimit in its image. -/
theorem isColimitCocone_comp_of_isFullInclusion {A K X : SSet.{u}} [Quasicategory A]
    [Quasicategory X] {i : A ⟶ X} (hi : IsFullInclusion i) {h : K ⊗ Δ[1] ⟶ A} {x y : A _⦋0⦌}
    (hh : InfinityCat.IsColimitCocone h x) {c : K ⊗ Δ[1] ⟶ X}
    (hc : InfinityCat.IsColimitCocone c (i.app _ y)) (h₀ : ι₀ ≫ c = ι₀ ≫ h ≫ i) :
    InfinityCat.IsColimitCocone (h ≫ i) (i.app _ x) := by
  obtain ⟨h', hh₀, rfl, hh'⟩ := exists_isColimitCocone_of_isFullInclusion hi hc
    (h₀.trans (Category.assoc _ _ _).symm)
  exact isColimitCocone_comp_of_eq i hh₀ hh' hc hh

/-- Edges form a product in the homotopy category exactly when their classes do. -/
theorem isHomotopyProduct_iff_nonempty_isLimit {C : SSet.{u}} {S : Type u} {n : ℕ} (σ : S ≃ Fin n)
    {x x' : C _⦋0⦌} {a : S → C _⦋0⦌} {a' : Fin n → C _⦋0⦌} {e : ∀ s, SSet.Edge x (a s)}
    {e' : ∀ s, SSet.Edge x' (a' s)} (hx : x = x') (he : ∀ s, (e s).edge = (e' (σ s)).edge) :
    IsHomotopyProduct e ↔ Nonempty (IsLimit (Fan.mk _ fun s => homotopyHom (e' s))) := by
  subst hx
  obtain rfl : a = a' ∘ σ := funext fun s =>
    (e s).tgt_eq.symm.trans ((congrArg (C.δ 0) (he s)).trans (e' (σ s)).tgt_eq)
  obtain rfl : e = fun s => e' (σ s) := funext fun s => SSet.Edge.ext (he s)
  constructor
  · intro h
    have hu : ∀ t : Fan fun s => homotopyObj (a' s),
        ∃! m, ∀ s, m ≫ homotopyHom (e' s) = t.proj s := fun t => by
      obtain ⟨w, hw⟩ := Truncated.HomotopyCategory.mk_surjective t.pt
      obtain ⟨pt, g⟩ := t
      subst hw
      obtain ⟨m, hm, hm'⟩ := (Function.bijective_iff_existsUnique _).1 (h w) fun s => g.app ⟨σ s⟩
      exact ⟨m, σ.forall_congr_right.1 (congrFun hm), fun m' h' => hm' m' (funext fun s => h' _)⟩
    choose l hl hu using hu
    exact ⟨Fan.IsLimit.mk _ l hl hu⟩
  · rintro ⟨l⟩ w
    let P : Fin n → Type u := fun s => homotopyObj w ⟶ homotopyObj (a' s)
    exact ⟨fun v v' h => Fan.IsLimit.hom_ext l _ _ (σ.forall_congr_right.1 (congrFun h)),
      fun m => ⟨Fan.IsLimit.lift l (Equiv.piCongrLeft P σ m), funext fun s =>
        (Fan.IsLimit.fac l _ _).trans (Equiv.piCongrLeft_apply_apply P σ m s)⟩⟩

variable {K : SSet.{u + 1}} (hK : IsSifted K) (hKs : ∀ n, Small.{u} (K.obj n))

include hK hKs

/-- **A sifted colimit of functors to spaces, formed value by value, keeps finite products.** -/
theorem isHomotopyProduct_map_of_isColimitCocone {I : SSet.{u + 1}}
    {h : K ⊗ Δ[1] ⟶ (ihom I).obj infinityCategoryOfSpaces.{u}}
    {x : ((ihom I).obj infinityCategoryOfSpaces.{u}) _⦋0⦌} (hx : ι₁ ≫ h = SSet.const x)
    (hev : ∀ v, InfinityCat.IsColimitCocone (h ≫ evalAt infinityCategoryOfSpaces.{u} v)
      ((evalAt infinityCategoryOfSpaces.{u} v).app _ x))
    {n : ℕ} {S : Type (u + 1)} (σ : S ≃ Fin n) {v : I _⦋0⦌} {a : S → I _⦋0⦌}
    (e : ∀ s, SSet.Edge v (a s))
    (he : ∀ j, IsHomotopyProduct fun s => (e s).map (SSet.homOfVertex ((ι₀ ≫ h).app _ j))) :
    IsHomotopyProduct fun s => (e s).map (SSet.homOfVertex x) := by
  let C := infinityCategoryOfSpaces.{u}
  let α : Fin n → ((ihom I).obj C ⊗ Δ[1] ⟶ C) := fun s => evalAtEdge C (e (σ.symm s))
  have α₀ : ∀ s, ι₀ ≫ α s = evalAt C v := fun s => ι₀_evalAtEdge C _
  have α₁ : ∀ s, ι₁ ≫ α s = evalAt C (a (σ.symm s)) := fun s => ι₁_evalAtEdge C _
  have hc : ∀ t, (IsHomotopyProduct fun s => (e s).map (SSet.homOfVertex t)) ↔
      Nonempty (IsLimit (Fan.mk _ fun s =>
        homotopyHom (MapEdge.component (α s) (α₀ s) (α₁ s) t))) := fun t =>
    isHomotopyProduct_iff_nonempty_isLimit σ (evalAt_app_eq_homOfVertex_app t v).symm fun s =>
      Eq.trans (by rw [σ.symm_apply_apply]; rfl) (component_evalAtEdge C (e (σ.symm (σ s))) t).symm
  exact (hc x).2 (nonempty_isLimit_fan_of_isColimitCocone hK hKs hx (hev v) (fun s => hev _)
    α α₀ α₁ fun j => (hc _).1 (he j))

end FurtherNotions

end
