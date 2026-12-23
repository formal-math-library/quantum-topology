/-
The two collages of a map of simplicial sets and their maps agree.
-/
import Canon.Bridge.Proofs.InfinityCat.KanExtensions.Collage
import Canon.Published2.Collage.Maps

/-!
# The collage of a map and its maps

`Published2.collage f` and `SSet.mapCollage f` are both the collage of a map `f : C ⟶ D` of
simplicial sets. They are isomorphic for every `f`, and the isomorphism matches the inclusions of
`C` at the time `0` and of `D` at the time `1`, the projections to `D` and the projections to the
interval `Δ[1]`.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace Published2.Links.Collage

variable {C D : SSet.{u}} (f : C ⟶ D)

/-- The simplices of the two collages agree: the lifts to `C` of the faces at the time `0` are
indexed by monotone maps in one of them and by morphisms of the simplex category in the other. The
first one also lists the faces at the time `1`, which the simplex of `D` determines. -/
def simplexEquiv (m : SimplexCategoryᵒᵖ) :
    SSet.CollageSimplex f (𝟙 D) m.unop ≃ SSet.mapCollage.Simplex f m where
  toFun x :=
    { base := x.c
      time := SSet.stdSimplex.objEquiv.symm (.mk x.ρ)
      source := fun _ g h => x.a g.unop.toOrderHom h
      f_source := fun _ g h => x.f_a g.unop.toOrderHom h
      map_source := fun _ _ g φ h _ => (x.a_map g.unop.toOrderHom φ.unop h).symm }
  invFun z :=
    { ρ := SSet.stdSimplex.asOrderHom z.time
      c := z.base
      a := fun k τ h => z.source (Quiver.Hom.op (X := k) (Y := m.unop) (.mk τ)) h
      b := fun k τ _ => D.map (Quiver.Hom.op (X := k) (Y := m.unop) (.mk τ)) z.base
      a_map := fun _ _ _ σ h => (z.map_source _ σ.op h _).symm
      b_map := fun k _ τ σ _ =>
        D.map_comp_apply (Quiver.Hom.op (X := k) (Y := m.unop) (.mk τ)) σ.op z.base
      f_a := fun _ _ h => z.f_source _ h
      g_b := fun _ _ _ => rfl }
  left_inv x := by
    obtain ⟨ρ, c, a, b, _, _, _, hb⟩ := x
    obtain rfl : b = fun k τ _ => D.map (Quiver.Hom.op (X := k) (Y := m.unop) (.mk τ)) c := by
      funext k τ h
      exact hb τ h
    rfl
  right_inv _ := rfl

/-- The two collages of a map of simplicial sets are isomorphic. -/
def collageIso : collage f ≅ SSet.mapCollage f :=
  NatIso.ofComponents (fun m => (simplexEquiv f m).toIso) fun _ => rfl

/-- The isomorphism matches the two inclusions of the source. -/
theorem source_collageIso :
    Published2.Collage.source f ≫ (collageIso f).hom = SSet.mapCollage.inclSource f :=
  rfl

/-- The isomorphism matches the two inclusions of the target. -/
theorem target_collageIso :
    Published2.Collage.target f ≫ (collageIso f).hom = SSet.mapCollage.inclBase f :=
  rfl

/-- The isomorphism matches the two projections to the target. -/
theorem collageIso_proj :
    (collageIso f).hom ≫ SSet.mapCollage.proj f = Published2.Collage.toTarget f :=
  rfl

/-- The isomorphism matches the two projections to the interval. -/
theorem collageIso_timeMap :
    (collageIso f).hom ≫ SSet.mapCollage.timeMap f = Published2.Collage.time f :=
  rfl

end Published2.Links.Collage
