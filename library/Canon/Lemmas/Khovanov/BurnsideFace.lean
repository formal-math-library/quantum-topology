/-
A face of the cube of resolutions carries a Khovanov functor to the Burnside category.
-/
import Canon.Khovanov.BurnsideFunctor
import Canon.Lemmas.Khovanov.BurnsideExists
import Canon.Lemmas.Khovanov.MoveCubes
import Canon.Lemmas.Khovanov.Incidence
import Canon.Lemmas.Khovanov.MergeSplit
import Canon.Lemmas.Khovanov.LadybugPlanar

/-!
# Khovanov functors on a face of the cube of resolutions

Let the cube of circles of a diagram code `D` be a face of the cube of circles of a code `D'`
in the sense of `KhovanovB.CubeFace.IsFace`, as it is when `D` is `D'` with a curl or a bigon
erased, and let `F'` be a functor from the cube of `D'` to the Burnside category that has the
values of a Khovanov functor: bijections `e'` from its values at the vertices to sets of
labellings, the Khovanov differential along the edges and the ladybug matching on the ladybug
faces.  This file shows that a functor `F` on the cube of `D` which is the restriction of `F'`
to the face, and there to the generators that lie over the generators of `D` with a fixed label
on the spectator circle, has the values of a Khovanov functor of `D`.

The restriction is given by its data: injections `φ` of the values at the vertices and `ψ` of
the correspondences of all morphisms, which commute with the source and target maps and with
the composition bijections of the two functors.  The statement therefore applies to any
construction of the restricted functor.

## Main results

* `KhovanovB.CubeFace.abs_inc_lift`: incidence numbers of a face up to sign, for cubes whose
  edge signs are not related.
* `KhovanovB.BurnsideFace.isLadybug_ext`, `KhovanovB.BurnsideFace.smooth_relabelDart_eq_succ`:
  ladybug configurations of the small code and their right pairs, seen in the large code.
* `KhovanovB.BurnsideFace.exists_equiv_of_isFace`: the bijections of the restricted functor,
  with the clauses on edges and on ladybug faces.
* `KhovanovB.BurnsideFace.isBurnsideFunctor_of_isFace`: the restricted functor is a Khovanov
  functor of the small code.
-/

namespace KhovanovB

open CategoryTheory Diagram Function ReidemeisterII CubeCommutes

namespace CubeFace

section Unsigned

variable {ι X : Type*} [DecidableEq ι] {Circ : (ι → Bool) → Type*}
  {circ : ∀ s, X → Circ s} {p q : ι → X} {m Δ : Bool → Bool → Bool → ℤ}
  {sgn : (ι → Bool) → ι → ℤ} {inc : Gen Circ → Gen Circ → ℤ}

/-- The absolute values of the incidence numbers of a cube whose signs are `1` or `-1` and whose
structure constants are not negative form an incidence function without signs. -/
theorem isCubeIncidence_abs (hI : IsCubeIncidence circ p q m Δ sgn inc)
    (hsgn : ∀ s c, |sgn s c| = 1) (hm : ∀ a b c, 0 ≤ m a b c) (hΔ : ∀ a b c, 0 ≤ Δ a b c) :
    IsCubeIncidence circ p q m Δ (fun _ _ => 1) fun x y => |inc x y| where
  support x y h := hI.support x y fun h0 => h (by rw [h0, abs_zero])
  of_not_agree x y c hc hy ha := by
    show |inc x y| = 0
    rw [hI.of_not_agree x y c hc hy ha, abs_zero]
  split x y c hc hy ha hpq := by
    show |inc x y| = _
    rw [hI.split x y c hc hy ha hpq, abs_mul, hsgn, abs_of_nonneg (hΔ _ _ _)]
  merge x y c hc hy ha hpq := by
    show |inc x y| = _
    rw [hI.merge x y c hc hy ha hpq, abs_mul, hsgn, abs_of_nonneg (hm _ _ _)]

end Unsigned

section Face

variable {ι ι' X X' : Type*} [DecidableEq ι] [DecidableEq ι']
  {Circ : (ι → Bool) → Type*} {Circ' : (ι' → Bool) → Type*}
  {circ : ∀ s, X → Circ s} {p q : ι → X} {circ' : ∀ s, X' → Circ' s} {p' q' : ι' → X'}
  {j : ι → ι'} {ext : (ι → Bool) → ι' → Bool} {φ : X → X'} {O : Set X'}
  {m Δ : Bool → Bool → Bool → ℤ} {sgn : (ι → Bool) → ι → ℤ} {sgn' : (ι' → Bool) → ι' → ℤ}
  {inc : Gen Circ → Gen Circ → ℤ} {inc' : Gen Circ' → Gen Circ' → ℤ}

/-- **Incidence numbers of a face, up to sign.**  Let the small cube be a face of the large
cube, with the same symmetric structure constants, none of them negative, and with signs `1` or
`-1` on the edges of both cubes, not necessarily the same.  Two lifts with the same label on the
spectator circle have an incidence number of the same absolute value as the generators they lie
over. -/
theorem abs_inc_lift (hF : IsFace circ p q circ' p' q' j ext φ O)
    (hI : IsCubeIncidence circ p q m Δ sgn inc) (hI' : IsCubeIncidence circ' p' q' m Δ sgn' inc')
    (hm : ∀ a b c, m a b c = m b a c) (hΔ : ∀ a b c, Δ a b c = Δ a c b)
    (hm0 : ∀ a b c, 0 ≤ m a b c) (hΔ0 : ∀ a b c, 0 ≤ Δ a b c)
    (hsgn : ∀ s c, |sgn s c| = 1) (hsgn' : ∀ s c, |sgn' s c| = 1)
    (hMS : ∀ s c, s c = false → MergeOrSplit (circ s) (circ (update s c true)) (p c) (q c))
    (hMS' : ∀ s c, s c = false → MergeOrSplit (circ' (ext s)) (circ' (ext (update s c true)))
      (p' (j c)) (q' (j c)))
    {x y : Gen Circ} {x' y' : Gen Circ'} {ℓ : Bool} (hx : Lift circ circ' ext φ O ℓ x x')
    (hy : Lift circ circ' ext φ O ℓ y y') : |inc' x' y'| = |inc x y| :=
  inc_lift hF (isCubeIncidence_abs hI hsgn hm0 hΔ0) (isCubeIncidence_abs hI' hsgn' hm0 hΔ0) hm hΔ
    (fun _ _ _ => rfl) hMS hMS' hx hy

end Face

end CubeFace


namespace BurnsideFace

variable {D D' : PD} {j : D.Crossing → D'.Crossing} {ext : D.State → D'.State}
  {φE : D.Edge → D'.Edge} {O : Set D'.Edge} {r : D.Crossing → ZMod 4}

/-- In a face given on the darts, two darts of the small code lie on one circle of a state
exactly when their images lie on one circle of the corresponding state of the large code. -/
theorem dartCircle_relabelDart_eq_iff
    (hF : CubeFace.IsFace D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2))
      D'.circleOf (fun c => D'.edgeOf (c, 0)) (fun c => D'.edgeOf (c, 2)) j ext φE O)
    (hdart : ∀ (t : D.State) (x : D.Dart),
      D'.circleOf (ext t) (φE (D.edgeOf x)) = D'.dartCircle (ext t) (PD.relabelDart j r x))
    (t : D.State) (x y : D.Dart) :
    D'.dartCircle (ext t) (PD.relabelDart j r x) = D'.dartCircle (ext t) (PD.relabelDart j r y) ↔
      D.dartCircle t x = D.dartCircle t y := by
  rw [← hdart, ← hdart]
  exact hF.iff t (D.edgeOf x) (D.edgeOf y)

/-- A dart of the large code at the image of a crossing is the image of a dart. -/
theorem relabelDart_sub (j : D.Crossing → D'.Crossing) (r : D.Crossing → ZMod 4) (a : D.Crossing)
    (i : ZMod 4) : PD.relabelDart j r (a, i - r a) = (j a, i) :=
  Prod.ext rfl (sub_add_cancel i (r a))

/-- **Ladybug configurations of a face.**  A ladybug configuration of the small code is a
ladybug configuration of the large code, at the corresponding state and crossings. -/
theorem isLadybug_ext
    (hF : CubeFace.IsFace D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2))
      D'.circleOf (fun c => D'.edgeOf (c, 0)) (fun c => D'.edgeOf (c, 2)) j ext φE O)
    (hdart : ∀ (t : D.State) (x : D.Dart),
      D'.circleOf (ext t) (φE (D.edgeOf x)) = D'.dartCircle (ext t) (PD.relabelDart j r x))
    {s : D.State} {a b : D.Crossing} (hl : IsLadybug D s a b) :
    IsLadybug D' (ext s) (j a) (j b) := by
  obtain ⟨hab, hsa, hsb, hall, hne⟩ := hl
  refine ⟨fun h => hab (hF.inj h), (hF.ext_apply s a).trans hsa, (hF.ext_apply s b).trans hsb,
    fun i k => ?_, ?_⟩
  · rw [← relabelDart_sub j r a i, ← relabelDart_sub j r b k,
      dartCircle_relabelDart_eq_iff hF hdart]
    exact hall _ _
  · rw [← hF.ext_update s a true]
    intro h
    apply hne
    have h2 : (2 : ZMod 4) = (0 - r b + 2) + r b := by ring
    have h0 : PD.relabelDart j r (b, 0 - r b + 2) = (j b, 2) := Prod.ext rfl h2.symm
    rw [← relabelDart_sub j r b 0, ← h0, dartCircle_relabelDart_eq_iff hF hdart] at h
    exact (D.dartCircle_opp_iff_zero _ b (0 - r b)).1 h

/-- **The ladybug matching of a face.**  If the right pair at a ladybug configuration of the
small code leaves the crossing `a` through the dart `(a, i)`, the right pair of the
corresponding configuration of the large code leaves through the image of that dart. -/
theorem smooth_relabelDart_eq_succ
    (hF : CubeFace.IsFace D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2))
      D'.circleOf (fun c => D'.edgeOf (c, 0)) (fun c => D'.edgeOf (c, 2)) j ext φE O)
    (hover : ∀ x i, D'.isOver (j x, i + r x) = D.isOver (x, i))
    {s : D.State} {a : D.Crossing} {i : ZMod 4} (h : D.smooth s (a, i) = (a, i + 1)) :
    D'.smooth (ext s) (j a, i + r a) = (j a, i + r a + 1) := by
  rw [LadybugFace.smooth_eq_succ_iff] at h ⊢
  rw [hover, hF.ext_apply]
  exact h


/-- The states of a face that correspond to two states of the small cube joined by a morphism
are joined by a morphism of the large cube. -/
def faceHom
    (hF : CubeFace.IsFace D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2))
      D'.circleOf (fun c => D'.edgeOf (c, 0)) (fun c => D'.edgeOf (c, 2)) j ext φE O)
    {s t : D.State}
    (f : (⟨⟨s⟩⟩ : LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨t⟩⟩) :
    (⟨⟨ext s⟩⟩ : LocallyDiscrete (Burnside.Cube D'.numCrossings)) ⟶ ⟨⟨ext t⟩⟩ :=
  ⟨⟨⟨fun i' => by
    by_cases h : ∃ c, j c = i'
    · obtain ⟨c, rfl⟩ := h
      show ext t (j c) ≤ ext s (j c)
      rw [hF.ext_apply, hF.ext_apply]
      exact f.as.down.down c
    · show ext t i' ≤ ext s i'
      rw [hF.ext_off t s i' fun c hc => h ⟨c, hc⟩]⟩⟩⟩

/-- The absolute value of an entry of the Khovanov differential between two generators of the
small code is that of the entry between their lifts to a face of the large code. -/
theorem abs_incidence_lift
    (hF : CubeFace.IsFace D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2))
      D'.circleOf (fun c => D'.edgeOf (c, 0)) (fun c => D'.edgeOf (c, 2)) j ext φE O)
    {ℓ : Bool} {x y : EnhancedState D} {x' y' : EnhancedState D'}
    (hx : CubeFace.Lift D.circleOf D'.circleOf ext φE O ℓ (EnhancedState.equivSigma D x)
      (EnhancedState.equivSigma D' x'))
    (hy : CubeFace.Lift D.circleOf D'.circleOf ext φE O ℓ (EnhancedState.equivSigma D y)
      (EnhancedState.equivSigma D' y')) :
    |incidence D' x' y'| = |incidence D x y| := by
  rw [incidence_eq_planarCube D'.isPlanar, incidence_eq_planarCube D.isPlanar]
  have hsgn : ∀ (n : ℕ) (s : Fin n → Bool) (c : Fin n), |CubeCommutes.edgeSign s c| = 1 := by
    intro n s c
    unfold CubeCommutes.edgeSign
    rw [abs_pow, abs_neg, abs_one, one_pow]
  refine CubeFace.abs_inc_lift hF (CubeFace.isCubeIncidence_cubeIncidence _ _ _ _ _)
    (CubeFace.isCubeIncidence_cubeIncidence _ _ _ _ _) (by decide) (by decide) (by decide)
    (by decide) (hsgn _) (hsgn _) (isMergeSplit_of_isPlanar D.isPlanar) ?_ hx hy
  intro s c hc
  rw [hF.ext_update]
  exact isMergeSplit_of_isPlanar D'.isPlanar (ext s) (j c) ((hF.ext_apply s c).trans hc)


section Main

variable {P : ∀ s : D.State, (D.Circle s → Bool) → Prop}
  {P' : ∀ s : D'.State, (D'.Circle s → Bool) → Prop}
  {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube D.numCrossings))
    Burnside.FiniteSet.{0}}
  {F' : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube D'.numCrossings))
    Burnside.FiniteSet.{0}}
  {e' : ∀ s : D'.State, (F'.obj ⟨⟨s⟩⟩).carrier ≃ {l : D'.Circle s → Bool // P' s l}}

/-- **The restriction of a Khovanov functor to a face.**  Let the cube of circles of `D` be a
face of the cube of circles of `D'`, given on the darts by a relabelling, with spectator circle
`O`.  Let `F'` be a functor on the cube of `D'` with bijections `e'` from its values to
labellings, which satisfies the clauses on edges and on ladybug faces of a Khovanov functor.
Let `F` be a functor on the cube of `D` with injections `φ` of its values into the values of
`F'` at the states of the face, whose images are the elements lying over generators of `D` with
the label `ℓ` on the spectator circle, and with injections `ψ` of its correspondences into
those of `F'`, onto the elements with source and target in the images of `φ`, which commute
with the source and target maps and with the composition bijections.  Then there are bijections
`e` from the values of `F` to the labellings of the states of `D`, over which `φ` is the lift
of generators, and `F` satisfies the two clauses with them.  The sets of labellings are cut
out by conditions `P` and `P'` that correspond under lifting. -/
theorem exists_equiv_of_isFace
    (hF : CubeFace.IsFace D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2))
      D'.circleOf (fun c => D'.edgeOf (c, 0)) (fun c => D'.edgeOf (c, 2)) j ext φE O)
    (hdart : ∀ (t : D.State) (x : D.Dart),
      D'.circleOf (ext t) (φE (D.edgeOf x)) = D'.dartCircle (ext t) (PD.relabelDart j r x))
    (hover : ∀ x i, D'.isOver (j x, i + r x) = D.isOver (x, i))
    (ℓ : Bool)
    (hP : ∀ (s : D.State) (l : D.Circle s → Bool) (l' : D'.Circle (ext s) → Bool),
      CubeFace.Lift D.circleOf D'.circleOf ext φE O ℓ ⟨s, l⟩ ⟨ext s, l'⟩ →
        (P s l ↔ P' (ext s) l'))
    (hedge' : ∀ (s : D'.State) (c : D'.Crossing), s c = false →
      ∀ (f : (⟨⟨Function.update s c true⟩⟩ : LocallyDiscrete (Burnside.Cube D'.numCrossings)) ⟶
          ⟨⟨s⟩⟩)
        (x : (F'.obj ⟨⟨Function.update s c true⟩⟩).carrier) (y : (F'.obj ⟨⟨s⟩⟩).carrier),
        Nat.card {t : (F'.map f).carrier // (F'.map f).source t = x ∧ (F'.map f).target t = y} =
          if incidence D' ⟨s, (e' s y).1⟩ ⟨Function.update s c true, (e' _ x).1⟩ = 0 then 0
          else 1)
    (hlady' : ∀ (s : D'.State) (a b : D'.Crossing), IsLadybug D' s a b →
      ∀ (f₁ : (⟨⟨Function.update (Function.update s a true) b true⟩⟩ :
            LocallyDiscrete (Burnside.Cube D'.numCrossings)) ⟶ ⟨⟨Function.update s a true⟩⟩)
        (f₂ : (⟨⟨Function.update s a true⟩⟩ :
            LocallyDiscrete (Burnside.Cube D'.numCrossings)) ⟶ ⟨⟨s⟩⟩)
        (g₁ : (⟨⟨Function.update (Function.update s a true) b true⟩⟩ :
            LocallyDiscrete (Burnside.Cube D'.numCrossings)) ⟶ ⟨⟨Function.update s b true⟩⟩)
        (g₂ : (⟨⟨Function.update s b true⟩⟩ :
            LocallyDiscrete (Burnside.Cube D'.numCrossings)) ⟶ ⟨⟨s⟩⟩)
        (p : (F'.map f₁ ≫ F'.map f₂).carrier) (q : (F'.map g₁ ≫ F'.map g₂).carrier),
        (F'.mapComp f₁ f₂).toEquiv p = (F'.mapComp g₁ g₂).toEquiv q →
        ∀ Z₁ Z₂, LadybugMatched D' s a b Z₁ Z₂ →
          (e' _ ((F'.map f₁).target p.1.2)).1 Z₁ = (e' _ ((F'.map g₁).target q.1.2)).1 Z₂)
    (φ : ∀ s : D.State, (F.obj ⟨⟨s⟩⟩).carrier → (F'.obj ⟨⟨ext s⟩⟩).carrier)
    (hφ : ∀ s, Injective (φ s))
    (hφ_range : ∀ (s : D.State) (x' : (F'.obj ⟨⟨ext s⟩⟩).carrier), (∃ x, φ s x = x') ↔
      ∃ l, CubeFace.Lift D.circleOf D'.circleOf ext φE O ℓ ⟨s, l⟩ ⟨ext s, (e' (ext s) x').1⟩)
    (ψ : ∀ {s t : D.State}
      (f : (⟨⟨s⟩⟩ : LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨t⟩⟩)
      (f' : (⟨⟨ext s⟩⟩ : LocallyDiscrete (Burnside.Cube D'.numCrossings)) ⟶ ⟨⟨ext t⟩⟩),
      (F.map f).carrier → (F'.map f').carrier)
    (hψ : ∀ {s t : D.State}
      (f : (⟨⟨s⟩⟩ : LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨t⟩⟩)
      (f' : (⟨⟨ext s⟩⟩ : LocallyDiscrete (Burnside.Cube D'.numCrossings)) ⟶ ⟨⟨ext t⟩⟩),
      Injective (ψ f f'))
    (hψ_source : ∀ {s t : D.State}
      (f : (⟨⟨s⟩⟩ : LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨t⟩⟩)
      (f' : (⟨⟨ext s⟩⟩ : LocallyDiscrete (Burnside.Cube D'.numCrossings)) ⟶ ⟨⟨ext t⟩⟩)
      (a : (F.map f).carrier), (F'.map f').source (ψ f f' a) = φ s ((F.map f).source a))
    (hψ_target : ∀ {s t : D.State}
      (f : (⟨⟨s⟩⟩ : LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨t⟩⟩)
      (f' : (⟨⟨ext s⟩⟩ : LocallyDiscrete (Burnside.Cube D'.numCrossings)) ⟶ ⟨⟨ext t⟩⟩)
      (a : (F.map f).carrier), (F'.map f').target (ψ f f' a) = φ t ((F.map f).target a))
    (hψ_range : ∀ {s t : D.State}
      (f : (⟨⟨s⟩⟩ : LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨t⟩⟩)
      (f' : (⟨⟨ext s⟩⟩ : LocallyDiscrete (Burnside.Cube D'.numCrossings)) ⟶ ⟨⟨ext t⟩⟩)
      (a' : (F'.map f').carrier), (∃ x, φ s x = (F'.map f').source a') →
        (∃ y, φ t y = (F'.map f').target a') → ∃ a, ψ f f' a = a')
    (hψ_comp : ∀ {s t u : D.State}
      (f : (⟨⟨s⟩⟩ : LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨t⟩⟩)
      (g : (⟨⟨t⟩⟩ : LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨u⟩⟩)
      (f' : (⟨⟨ext s⟩⟩ : LocallyDiscrete (Burnside.Cube D'.numCrossings)) ⟶ ⟨⟨ext t⟩⟩)
      (g' : (⟨⟨ext t⟩⟩ : LocallyDiscrete (Burnside.Cube D'.numCrossings)) ⟶ ⟨⟨ext u⟩⟩)
      (p : (F.map f ≫ F.map g).carrier) (p' : (F'.map f' ≫ F'.map g').carrier),
      p'.1.1 = ψ g g' p.1.1 → p'.1.2 = ψ f f' p.1.2 →
        ψ (f ≫ g) (f' ≫ g') ((F.mapComp f g).toEquiv p) = (F'.mapComp f' g').toEquiv p') :
    ∃ e : ∀ s : D.State, (F.obj ⟨⟨s⟩⟩).carrier ≃ {l : D.Circle s → Bool // P s l},
      (∀ (s : D.State) (x : (F.obj ⟨⟨s⟩⟩).carrier),
        CubeFace.Lift D.circleOf D'.circleOf ext φE O ℓ ⟨s, (e s x).1⟩
          ⟨ext s, (e' (ext s) (φ s x)).1⟩) ∧
      (∀ (s : D.State) (c : D.Crossing), s c = false →
        ∀ (f : (⟨⟨Function.update s c true⟩⟩ : LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶
            ⟨⟨s⟩⟩)
          (x : (F.obj ⟨⟨Function.update s c true⟩⟩).carrier) (y : (F.obj ⟨⟨s⟩⟩).carrier),
          Nat.card {t : (F.map f).carrier // (F.map f).source t = x ∧ (F.map f).target t = y} =
            if incidence D ⟨s, (e s y).1⟩ ⟨Function.update s c true, (e _ x).1⟩ = 0 then 0
            else 1) ∧
      ∀ (s : D.State) (a b : D.Crossing), IsLadybug D s a b →
        ∀ (f₁ : (⟨⟨Function.update (Function.update s a true) b true⟩⟩ :
              LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨Function.update s a true⟩⟩)
          (f₂ : (⟨⟨Function.update s a true⟩⟩ :
              LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨s⟩⟩)
          (g₁ : (⟨⟨Function.update (Function.update s a true) b true⟩⟩ :
              LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨Function.update s b true⟩⟩)
          (g₂ : (⟨⟨Function.update s b true⟩⟩ :
              LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨s⟩⟩)
          (p : (F.map f₁ ≫ F.map f₂).carrier) (q : (F.map g₁ ≫ F.map g₂).carrier),
          (F.mapComp f₁ f₂).toEquiv p = (F.mapComp g₁ g₂).toEquiv q →
          ∀ Z₁ Z₂, LadybugMatched D s a b Z₁ Z₂ →
            (e _ ((F.map f₁).target p.1.2)).1 Z₁ = (e _ ((F.map g₁).target q.1.2)).1 Z₂ := by
  classical
  -- the labelling under an element of `F`
  have hex : ∀ (s : D.State) (x : (F.obj ⟨⟨s⟩⟩).carrier), ∃ l : D.Circle s → Bool,
      CubeFace.Lift D.circleOf D'.circleOf ext φE O ℓ ⟨s, l⟩ ⟨ext s, (e' (ext s) (φ s x)).1⟩ :=
    fun s x => (hφ_range s (φ s x)).1 ⟨x, rfl⟩
  choose lab hlab using hex
  have hPlab : ∀ s x, P s (lab s x) := fun s x =>
    (hP s _ _ (hlab s x)).2 (e' (ext s) (φ s x)).2
  have hbij : ∀ s : D.State, Bijective fun x : (F.obj ⟨⟨s⟩⟩).carrier =>
      (⟨lab s x, hPlab s x⟩ : {l : D.Circle s → Bool // P s l}) := by
    intro s
    constructor
    · intro x y hxy
      have hl : lab s x = lab s y := congrArg Subtype.val hxy
      have h1 := hlab s x
      have h2 := hlab s y
      rw [hl] at h1
      have h3 := CubeFace.Lift.unique_right hF h1 h2
      have h4 : (e' (ext s) (φ s x)).1 = (e' (ext s) (φ s y)).1 :=
        eq_of_heq (Sigma.mk.inj_iff.1 h3).2
      exact hφ s ((e' (ext s)).injective (Subtype.ext h4))
    · rintro ⟨l, hl⟩
      obtain ⟨⟨s', l'⟩, hl'⟩ := CubeFace.exists_lift hF (⟨s, l⟩ : Gen D.Circle) ℓ
      have hs' : s' = ext s := hl'.1
      subst hs'
      have hPl' : P' (ext s) l' := (hP s l l' hl').1 hl
      obtain ⟨x, hx⟩ := (hφ_range s ((e' (ext s)).symm ⟨l', hPl'⟩)).2
        ⟨l, by rw [Equiv.apply_symm_apply]; exact hl'⟩
      refine ⟨x, Subtype.ext ?_⟩
      have h1 := hlab s x
      rw [hx, Equiv.apply_symm_apply] at h1
      exact eq_of_heq (Sigma.mk.inj_iff.1 (CubeFace.Lift.unique_left hF h1 hl')).2
  refine ⟨fun s => Equiv.ofBijective _ (hbij s), fun s x => hlab s x, ?_, ?_⟩
  · -- the clause on edges
    intro s c hc f x y
    have f' := faceHom hF f
    have hcard : Nat.card {t : (F.map f).carrier // (F.map f).source t = x ∧
          (F.map f).target t = y} =
        Nat.card {t : (F'.map f').carrier // (F'.map f').source t = φ _ x ∧
          (F'.map f').target t = φ s y} := by
      refine Nat.card_congr (Equiv.ofBijective
        (fun t => ⟨ψ f f' t.1, by rw [hψ_source, t.2.1], by rw [hψ_target, t.2.2]⟩) ⟨?_, ?_⟩)
      · intro t t' htt'
        exact Subtype.ext (hψ f f' (congrArg Subtype.val htt'))
      · rintro ⟨t', h1, h2⟩
        obtain ⟨a, ha⟩ := hψ_range f f' t' ⟨x, h1.symm⟩ ⟨y, h2.symm⟩
        refine ⟨⟨a, ?_, ?_⟩, Subtype.ext ha⟩
        · apply hφ
          rw [← hψ_source f f', ha, h1]
        · apply hφ
          rw [← hψ_target f f', ha, h2]
    rw [hcard, card_fibre_of_edges hedge' ((hF.ext_apply s c).trans hc)
      (hF.ext_update s c true) f' (φ _ x) (φ s y)]
    have habs := abs_incidence_lift hF (ℓ := ℓ) (x := ⟨s, lab s y⟩)
      (y := ⟨Function.update s c true, lab _ x⟩) (x' := ⟨ext s, (e' _ (φ s y)).1⟩)
      (y' := ⟨ext (Function.update s c true), (e' _ (φ _ x)).1⟩) (hlab s y) (hlab _ x)
    have hiff : incidence D' ⟨ext s, (e' _ (φ s y)).1⟩
          ⟨ext (Function.update s c true), (e' _ (φ _ x)).1⟩ = 0 ↔
        incidence D ⟨s, lab s y⟩ ⟨Function.update s c true, lab _ x⟩ = 0 := by
      rw [← abs_eq_zero, habs, abs_eq_zero]
    exact if_congr hiff rfl rfl
  · -- the clause on ladybug faces
    intro s a b hl f₁ f₂ g₁ g₂ p q hpq Z₁ Z₂ hZ
    obtain ⟨i, hi, rfl, rfl⟩ := hZ
    have hl' := isLadybug_ext hF hdart hl
    -- the clause of `F'` at states that are only known up to equality
    have gen : ∀ (sa sb sab : D'.State) (_ : sa = Function.update (ext s) (j a) true)
        (_ : sb = Function.update (ext s) (j b) true)
        (_ : sab = Function.update (Function.update (ext s) (j a) true) (j b) true)
        (f₁' : (⟨⟨sab⟩⟩ : LocallyDiscrete (Burnside.Cube D'.numCrossings)) ⟶ ⟨⟨sa⟩⟩)
        (f₂' : (⟨⟨sa⟩⟩ : LocallyDiscrete (Burnside.Cube D'.numCrossings)) ⟶ ⟨⟨ext s⟩⟩)
        (g₁' : (⟨⟨sab⟩⟩ : LocallyDiscrete (Burnside.Cube D'.numCrossings)) ⟶ ⟨⟨sb⟩⟩)
        (g₂' : (⟨⟨sb⟩⟩ : LocallyDiscrete (Burnside.Cube D'.numCrossings)) ⟶ ⟨⟨ext s⟩⟩)
        (p' : (F'.map f₁' ≫ F'.map f₂').carrier) (q' : (F'.map g₁' ≫ F'.map g₂').carrier),
        (F'.mapComp f₁' f₂').toEquiv p' = (F'.mapComp g₁' g₂').toEquiv q' →
        ∀ k : ZMod 4, D'.smooth (ext s) (j a, k) = (j a, k + 1) →
          (e' _ ((F'.map f₁').target p'.1.2)).1 (D'.dartCircle sa (j a, k)) =
            (e' _ ((F'.map g₁').target q'.1.2)).1 (D'.dartCircle sb (j a, k)) := by
      intro sa sb sab ha hb hab f₁' f₂' g₁' g₂' p' q' h k hk
      subst ha hb hab
      exact hlady' (ext s) (j a) (j b) hl' f₁' f₂' g₁' g₂' p' q' h _ _ ⟨k, hk, rfl, rfl⟩
    have f₁' := faceHom hF f₁
    have f₂' := faceHom hF f₂
    have g₁' := faceHom hF g₁
    have g₂' := faceHom hF g₂
    let p' : (F'.map f₁' ≫ F'.map f₂').carrier :=
      ⟨(ψ f₂ f₂' p.1.1, ψ f₁ f₁' p.1.2), by
        show (F'.map f₁').target (ψ f₁ f₁' p.1.2) = (F'.map f₂').source (ψ f₂ f₂' p.1.1)
        rw [hψ_target, hψ_source]
        exact congrArg (φ _) p.2⟩
    let q' : (F'.map g₁' ≫ F'.map g₂').carrier :=
      ⟨(ψ g₂ g₂' q.1.1, ψ g₁ g₁' q.1.2), by
        show (F'.map g₁').target (ψ g₁ g₁' q.1.2) = (F'.map g₂').source (ψ g₂ g₂' q.1.1)
        rw [hψ_target, hψ_source]
        exact congrArg (φ _) q.2⟩
    have hp' := hψ_comp f₁ f₂ f₁' f₂' p p' rfl rfl
    have hq' := hψ_comp g₁ g₂ g₁' g₂' q q' rfl rfl
    have hcomp : (F'.mapComp f₁' f₂').toEquiv p' = (F'.mapComp g₁' g₂').toEquiv q' := by
      rw [← hp', ← hq']
      exact congrArg (ψ (f₁ ≫ f₂) (f₁' ≫ f₂')) hpq
    have key := gen _ _ _ (hF.ext_update s a true) (hF.ext_update s b true)
      ((hF.ext_update _ b true).trans (congrArg (fun t => Function.update t (j b) true)
        (hF.ext_update s a true))) f₁' f₂' g₁' g₂' p' q' hcomp (i + r a)
      (smooth_relabelDart_eq_succ hF hover hi)
    have e1 : (F'.map f₁').target p'.1.2 = φ _ ((F.map f₁).target p.1.2) := hψ_target f₁ f₁' _
    have e2 : (F'.map g₁').target q'.1.2 = φ _ ((F.map g₁).target q.1.2) := hψ_target g₁ g₁' _
    rw [e1, e2] at key
    have L1 := (hlab _ ((F.map f₁).target p.1.2)).2.1 (D.edgeOf (a, i))
    have L2 := (hlab _ ((F.map g₁).target q.1.2)).2.1 (D.edgeOf (a, i))
    simp only [hdart] at L1 L2
    show lab _ ((F.map f₁).target p.1.2) (D.dartCircle _ (a, i)) =
      lab _ ((F.map g₁).target q.1.2) (D.dartCircle _ (a, i))
    exact L1.symm.trans (key.trans L2)

end Main

section Functor

variable {o : D.Orientation} {o' : D'.Orientation} {J J' : Set ℤ}
  {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube D.numCrossings))
    Burnside.FiniteSet.{0}}
  {F' : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube D'.numCrossings))
    Burnside.FiniteSet.{0}}

/-- **A Khovanov functor restricted to a face is a Khovanov functor.**  Let the cube of circles
of the oriented code `(D, o)` be a face of the cube of circles of `(D', o')`, given on the darts
by a relabelling, with spectator circle `O`, and suppose that lifting a generator of `D` to the
face, with the label `ℓ` on the spectator circle, carries the quantum gradings in `J` to those
in `J'`.  Let `F'` have the values of a Khovanov functor of `(D', o')` for `J'`, through the
bijections `e'`, and let `F` be a functor on the cube of `D` with injections `φ`, `ψ` into `F'`
over the face as in `KhovanovB.BurnsideFace.exists_equiv_of_isFace`.  Then `F` is a Khovanov
functor of `(D, o)` for `J`. -/
theorem isBurnsideFunctor_of_isFace
    (hF : CubeFace.IsFace D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2))
      D'.circleOf (fun c => D'.edgeOf (c, 0)) (fun c => D'.edgeOf (c, 2)) j ext φE O)
    (hdart : ∀ (t : D.State) (x : D.Dart),
      D'.circleOf (ext t) (φE (D.edgeOf x)) = D'.dartCircle (ext t) (PD.relabelDart j r x))
    (hover : ∀ x i, D'.isOver (j x, i + r x) = D.isOver (x, i))
    (ℓ : Bool)
    (hdeg : ∀ (s : D.State) (l : D.Circle s → Bool) (l' : D'.Circle (ext s) → Bool),
      CubeFace.Lift D.circleOf D'.circleOf ext φE O ℓ ⟨s, l⟩ ⟨ext s, l'⟩ →
        ((EnhancedState.mk s l).qDegree + (Finset.univ.filter fun c => D.sign o c = 1).card -
            2 * (Finset.univ.filter fun c => D.sign o c = -1).card ∈ J ↔
          (EnhancedState.mk (ext s) l').qDegree +
              (Finset.univ.filter fun c => D'.sign o' c = 1).card -
            2 * (Finset.univ.filter fun c => D'.sign o' c = -1).card ∈ J'))
    (e' : ∀ s : D'.State, (F'.obj ⟨⟨s⟩⟩).carrier ≃
      {l : D'.Circle s → Bool //
        (EnhancedState.mk s l).qDegree + (Finset.univ.filter fun c => D'.sign o' c = 1).card -
          2 * (Finset.univ.filter fun c => D'.sign o' c = -1).card ∈ J'})
    (hedge' : ∀ (s : D'.State) (c : D'.Crossing), s c = false →
      ∀ (f : (⟨⟨Function.update s c true⟩⟩ : LocallyDiscrete (Burnside.Cube D'.numCrossings)) ⟶
          ⟨⟨s⟩⟩)
        (x : (F'.obj ⟨⟨Function.update s c true⟩⟩).carrier) (y : (F'.obj ⟨⟨s⟩⟩).carrier),
        Nat.card {t : (F'.map f).carrier // (F'.map f).source t = x ∧ (F'.map f).target t = y} =
          if differentialCoeff D' ⟨Function.update s c true, (e' _ x).1⟩ ⟨s, (e' s y).1⟩ = 0
          then 0 else 1)
    (hlady' : ∀ (s : D'.State) (a b : D'.Crossing), IsLadybug D' s a b →
      ∀ (f₁ : (⟨⟨Function.update (Function.update s a true) b true⟩⟩ :
            LocallyDiscrete (Burnside.Cube D'.numCrossings)) ⟶ ⟨⟨Function.update s a true⟩⟩)
        (f₂ : (⟨⟨Function.update s a true⟩⟩ :
            LocallyDiscrete (Burnside.Cube D'.numCrossings)) ⟶ ⟨⟨s⟩⟩)
        (g₁ : (⟨⟨Function.update (Function.update s a true) b true⟩⟩ :
            LocallyDiscrete (Burnside.Cube D'.numCrossings)) ⟶ ⟨⟨Function.update s b true⟩⟩)
        (g₂ : (⟨⟨Function.update s b true⟩⟩ :
            LocallyDiscrete (Burnside.Cube D'.numCrossings)) ⟶ ⟨⟨s⟩⟩)
        (p : (F'.map f₁ ≫ F'.map f₂).carrier) (q : (F'.map g₁ ≫ F'.map g₂).carrier),
        (F'.mapComp f₁ f₂).toEquiv p = (F'.mapComp g₁ g₂).toEquiv q →
        ∀ Z₁ Z₂, LadybugMatched D' s a b Z₁ Z₂ →
          (e' _ ((F'.map f₁).target p.1.2)).1 Z₁ = (e' _ ((F'.map g₁).target q.1.2)).1 Z₂)
    (φ : ∀ s : D.State, (F.obj ⟨⟨s⟩⟩).carrier → (F'.obj ⟨⟨ext s⟩⟩).carrier)
    (hφ : ∀ s, Injective (φ s))
    (hφ_range : ∀ (s : D.State) (x' : (F'.obj ⟨⟨ext s⟩⟩).carrier), (∃ x, φ s x = x') ↔
      ∃ l, CubeFace.Lift D.circleOf D'.circleOf ext φE O ℓ ⟨s, l⟩ ⟨ext s, (e' (ext s) x').1⟩)
    (ψ : ∀ {s t : D.State}
      (f : (⟨⟨s⟩⟩ : LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨t⟩⟩)
      (f' : (⟨⟨ext s⟩⟩ : LocallyDiscrete (Burnside.Cube D'.numCrossings)) ⟶ ⟨⟨ext t⟩⟩),
      (F.map f).carrier → (F'.map f').carrier)
    (hψ : ∀ {s t : D.State}
      (f : (⟨⟨s⟩⟩ : LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨t⟩⟩)
      (f' : (⟨⟨ext s⟩⟩ : LocallyDiscrete (Burnside.Cube D'.numCrossings)) ⟶ ⟨⟨ext t⟩⟩),
      Injective (ψ f f'))
    (hψ_source : ∀ {s t : D.State}
      (f : (⟨⟨s⟩⟩ : LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨t⟩⟩)
      (f' : (⟨⟨ext s⟩⟩ : LocallyDiscrete (Burnside.Cube D'.numCrossings)) ⟶ ⟨⟨ext t⟩⟩)
      (a : (F.map f).carrier), (F'.map f').source (ψ f f' a) = φ s ((F.map f).source a))
    (hψ_target : ∀ {s t : D.State}
      (f : (⟨⟨s⟩⟩ : LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨t⟩⟩)
      (f' : (⟨⟨ext s⟩⟩ : LocallyDiscrete (Burnside.Cube D'.numCrossings)) ⟶ ⟨⟨ext t⟩⟩)
      (a : (F.map f).carrier), (F'.map f').target (ψ f f' a) = φ t ((F.map f).target a))
    (hψ_range : ∀ {s t : D.State}
      (f : (⟨⟨s⟩⟩ : LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨t⟩⟩)
      (f' : (⟨⟨ext s⟩⟩ : LocallyDiscrete (Burnside.Cube D'.numCrossings)) ⟶ ⟨⟨ext t⟩⟩)
      (a' : (F'.map f').carrier), (∃ x, φ s x = (F'.map f').source a') →
        (∃ y, φ t y = (F'.map f').target a') → ∃ a, ψ f f' a = a')
    (hψ_comp : ∀ {s t u : D.State}
      (f : (⟨⟨s⟩⟩ : LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨t⟩⟩)
      (g : (⟨⟨t⟩⟩ : LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨u⟩⟩)
      (f' : (⟨⟨ext s⟩⟩ : LocallyDiscrete (Burnside.Cube D'.numCrossings)) ⟶ ⟨⟨ext t⟩⟩)
      (g' : (⟨⟨ext t⟩⟩ : LocallyDiscrete (Burnside.Cube D'.numCrossings)) ⟶ ⟨⟨ext u⟩⟩)
      (p : (F.map f ≫ F.map g).carrier) (p' : (F'.map f' ≫ F'.map g').carrier),
      p'.1.1 = ψ g g' p.1.1 → p'.1.2 = ψ f f' p.1.2 →
        ψ (f ≫ g) (f' ≫ g') ((F.mapComp f g).toEquiv p) = (F'.mapComp f' g').toEquiv p') :
    IsBurnsideFunctor D o J F := by
  obtain ⟨e, -, hedge, hlady⟩ := exists_equiv_of_isFace
    (P := fun s l => (EnhancedState.mk s l).qDegree +
        (Finset.univ.filter fun c => D.sign o c = 1).card -
      2 * (Finset.univ.filter fun c => D.sign o c = -1).card ∈ J)
    (e' := e') hF hdart hover ℓ hdeg hedge' hlady' φ hφ hφ_range ψ hψ hψ_source hψ_target
    hψ_range hψ_comp
  exact ⟨e, hedge, hlady⟩

end Functor

end BurnsideFace

end KhovanovB
