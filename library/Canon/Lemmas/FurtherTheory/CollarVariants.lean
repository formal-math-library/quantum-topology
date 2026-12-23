/-
The negation of the first coordinate on unions of cubes.
-/
import Canon.ChainFactorization.CubeNerve
import Canon.Lemmas.ChainFactorization.CubeUnions
import Canon.Lemmas.ChainFactorization.OperadicNerveFunctorMonoidal

/-!
# Cubes with the first coordinate negated

The negation of the first coordinate turns the rectilinear embeddings of unions of cubes into
rectilinear embeddings.  This is a symmetric monoidal functor.

## Main definitions and results

* `FurtherTheory.CollarVariants.flipFunctor`: cubes with the first coordinate negated.
* `FurtherTheory.CollarVariants.isSymMonFunctor_flip`: it is symmetric monoidal.
-/

open CategoryTheory InfinityCat FactorizationHomology ChainFactorization

noncomputable section

namespace FurtherTheory.CollarVariants

variable {d : ℕ}

/-- A point with its first coordinate negated. -/
def flip (x : Fin (d + 1) → ℝ) : Fin (d + 1) → ℝ :=
  Fin.cons (-x 0) (Fin.tail x)

theorem flip_flip (x : Fin (d + 1) → ℝ) : flip (flip x) = x := by
  funext i
  induction i using Fin.cases <;> simp [flip, Fin.tail]

/-- A point of the cube with its first coordinate negated. -/
def flipCube : C(Cube (d + 1), Cube (d + 1)) where
  toFun y := ⟨flip y.1, fun i => by
    induction i using Fin.cases with
    | zero => simpa [flip] using y.2 0
    | succ j => simpa [flip, Fin.tail] using y.2 j.succ⟩
  continuous_toFun := Continuous.subtype_mk (((continuous_apply (0 : Fin (d + 1))).neg.finCons
    (continuous_pi fun j : Fin d => continuous_apply j.succ)).comp continuous_subtype_val) _

theorem flipCube_flipCube (y : Cube (d + 1)) : flipCube (flipCube y) = y :=
  Subtype.ext (flip_flip y.1)

/-- A rectilinear map conjugated by the negation of the first coordinate. -/
def flipRect (ρ : RectMap (d + 1)) : RectMap (d + 1) :=
  ⟨(ρ.scale, flip ρ.shift), fun i => ⟨ρ.scale_pos i, by
    induction i using Fin.cases with
    | zero => simpa [flip, RectMap.shift, RectMap.scale] using (ρ.2 0).2
    | succ j => simpa [flip, Fin.tail, RectMap.shift, RectMap.scale] using (ρ.2 j.succ).2⟩⟩

theorem flipCube_apply (ρ : RectMap (d + 1)) (y : Cube (d + 1)) :
    flipCube (ρ.apply (flipCube y)) = (flipRect ρ).apply y := by
  refine Subtype.ext (funext fun i => ?_)
  change flip (fun i => ρ.scale i * flip y.1 i + ρ.shift i) i =
    ρ.scale i * y.1 i + flip ρ.shift i
  induction i using Fin.cases with
  | zero => simp [flip]; ring
  | succ j => simp [flip, Fin.tail]

/-- The negation of the first coordinate in every cube. -/
def flipPts (k : ℕ) : C(Fin k × Cube (d + 1), Fin k × Cube (d + 1)) :=
  (ContinuousMap.id _).prodMap flipCube

theorem flipPts_flipPts {k : ℕ} (p : Fin k × Cube (d + 1)) : flipPts k (flipPts k p) = p :=
  Prod.ext rfl (flipCube_flipCube p.2)

theorem isRectPair_flip {k l : ℕ} {j : C(Fin k × Cube (d + 1), Fin l × Cube (d + 1))}
    {γ : C((Fin k × Cube (d + 1)) × unitInterval, GLn (d + 1))} (hj : IsRectPair j γ) :
    IsRectPair ((flipPts l).comp (j.comp (flipPts k)))
      (γ.comp ((flipPts k).prodMap (ContinuousMap.id _))) := by
  rw [isRectPair_iff] at hj ⊢
  refine ⟨fun p q hpq => ?_, fun c => ?_⟩
  · have e := congrArg (flipPts l) hpq
    simp only [ContinuousMap.comp_apply, flipPts_flipPts] at e
    rw [← flipPts_flipPts p, hj.1 e, flipPts_flipPts]
  · obtain ⟨c', ρ, hρ⟩ := hj.2 c
    refine ⟨c', flipRect ρ, fun y => ⟨?_, fun t => (hρ (flipCube y)).2 t⟩⟩
    change flipPts l (j (c, flipCube y)) = _
    rw [(hρ _).1]
    exact Prod.ext rfl (flipCube_apply ρ y)

/-- The unions of cubes with the first coordinate negated. -/
def flipFunctor : CubeObj (d + 1) ⥤ CubeObj (d + 1) where
  obj a := a
  map {a b} f := ⟨⟨((flipPts b.down).comp (f.1.map.comp (flipPts a.down)),
      f.1.path.comp ((flipPts a.down).prodMap (ContinuousMap.id _))),
    (isRectPair_flip f.2).isEmb1⟩, isRectPair_flip f.2⟩
  map_id a := Subtype.ext (Emb1.ext (ContinuousMap.ext flipPts_flipPts)
    (ContinuousMap.ext fun _ => rfl))
  map_comp {a b c} f g := Subtype.ext (Emb1.ext
    (ContinuousMap.ext fun p => by
      change flipPts c.down (g.1.map (f.1.map (flipPts a.down p))) =
        flipPts c.down (g.1.map (flipPts b.down (flipPts b.down (f.1.map (flipPts a.down p)))))
      rw [flipPts_flipPts])
    (ContinuousMap.ext fun p => by
      change g.1.path (f.1.map (flipPts a.down p.1), p.2) * f.1.path (flipPts a.down p.1, p.2) =
        g.1.path (flipPts b.down (flipPts b.down (f.1.map (flipPts a.down p.1))), p.2) *
          f.1.path (flipPts a.down p.1, p.2)
      rw [flipPts_flipPts]))

theorem keepsDisjoint_flipFunctor :
    KeepsDisjoint (CubeObj.points (d + 1)) (CubeObj.points (d + 1)) (flipFunctor (d := d)) := by
  refine ⟨fun f _ => ((flipFunctor (d := d)).map f).1.injective_map,
    fun {X X' Y} f g hfg => ?_⟩
  change Disjoint (Set.range f.1.map) (Set.range g.1.map) at hfg
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
  refine Set.disjoint_left.1 hfg ⟨flipPts X.down p, rfl⟩ ⟨flipPts X'.down q, ?_⟩
  have e := congrArg (flipPts Y.down) hq
  change flipPts Y.down (flipPts Y.down _) = flipPts Y.down (flipPts Y.down _) at e
  rwa [flipPts_flipPts, flipPts_flipPts] at e

theorem continuous_flipFunctor_map (a b : CubeObj (d + 1)) :
    Continuous fun f : a ⟶ b => (flipFunctor (d := d)).map f := by
  refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _) _
  · exact (ContinuousMap.continuous_postcomp _).comp ((ContinuousMap.continuous_precomp _).comp
      ((Emb1.continuous_map _ _).comp continuous_subtype_val))
  · exact (ContinuousMap.continuous_precomp _).comp
      ((Emb1.continuous_path _ _).comp continuous_subtype_val)

/-- The negation of the first coordinate is symmetric monoidal on unions of cubes. -/
theorem isSymMonFunctor_flip :
    IsSymMonFunctor (OperadicNerve.proj (CubeObj.points (d + 1)) CubeObj.continuous_comp)
      (OperadicNerve.proj (CubeObj.points (d + 1)) CubeObj.continuous_comp)
      (operadicNerveMap (keepsDisjoint_flipFunctor (d := d)) continuous_flipFunctor_map) := by
  refine isSymMonFunctor_operadicNerveMap _ _ fun ι _ M => ?_
  let S : CubeObj (d + 1) := ⟨Nat.card (Σ i, Fin (M i).down)⟩
  have hS := isDisjointUnion_cubeObj M S (Finite.equivFin _)
  refine ⟨S, _, hS, ?_⟩
  refine Eq.mp (congrArg (IsDisjointUnion _ _ _) (funext fun i => ?_)) hS
  refine Subtype.ext (Emb1.ext (ContinuousMap.ext fun p => ?_) (ContinuousMap.ext fun _ => rfl))
  exact Prod.ext rfl (flipCube_flipCube p.2).symm

end FurtherTheory.CollarVariants
