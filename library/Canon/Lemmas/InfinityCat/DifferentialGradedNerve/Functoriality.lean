import Canon.InfinityCat.DifferentialGradedNerve.Nerve

/-!
# The differential graded nerve of a functor

A differential graded functor applies to the objects and morphisms of a simplex of the nerve, so it
gives a map of nerves.

See more: Lurie, *Higher algebra*, Section 1.3.1.

## Main definitions

* `InfinityCat.dgNerveMap`: the map of nerves.
-/

universe w v u

open CategoryTheory Simplicial Opposite

noncomputable section

namespace InfinityCat

open EnrichedDGCategory

variable {k : Type w} [CommRing k] {C D : Type u} [EnrichedDGCategory.{v} k C]
  [EnrichedDGCategory.{v} k D] (F : EnrichedDGFunctor k C D)

/-- The image of a simplex of the nerve under a differential graded functor. -/
def DGNerve.Simplex.image {n : ℕ} (x : DGNerve.Simplex k C n) : DGNerve.Simplex k D n :=
  have hd : ∀ {X Y : C} (p q : ℤ) (f : (hom (k := k) X Y).X p),
      ((hom (k := k) (F.obj X) (F.obj Y)).d p q).hom (((F.map X Y).f p).hom f) =
        ((F.map X Y).f q).hom (((hom (k := k) X Y).d p q).hom f) :=
    fun p q f => congrArg (fun φ => φ.hom f) ((F.map _ _).comm p q)
  { obj := fun i => F.obj (x.obj i)
    f := fun m i j c h => ((F.map _ _).f m).hom (x.f m i j c h)
    f_self := fun i c h => (congrArg _ (x.f_self i c h)).trans (F.map_id _)
    f_eq_zero := fun m i j c h hn => (congrArg _ (x.f_eq_zero m i j c h hn)).trans (map_zero _)
    d_f_zero := fun i j c h hs => by rw [hd, x.d_f_zero i j c h hs, map_zero]
    d_f_succ := fun m i j c h hs => by
      rw [hd, x.d_f_succ m i j c h hs, map_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Units.smul_def, Units.smul_def, map_zsmul, map_sub, F.map_comp] }

/-- The map of nerves of a differential graded functor. -/
def dgNerveMap : dgNerve k C ⟶ dgNerve k D where
  app _ := ↾fun x => x.image F
  naturality _ _ _ := rfl

end InfinityCat
