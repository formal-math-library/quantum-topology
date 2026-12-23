/-
One more circle in a record put together from records.
-/
import Canon.Lemmas.BarNatan.Assembly.SharedCurves
import Canon.Lemmas.FurtherNotions.TangleMovieIsotopy.Grown

/-!
# One more circle in one of the pieces of a record

When the diagram in one of the holes of an arc diagram gets one more circle, the record put together
from the pieces gets one more circle.

## Main results

* `FurtherNotions.exists_grown_of_grown`: the record gets one more circle, and its other curves are the
  curves that it had before.
* `FurtherNotions.exists_grown`: the case of the empty diagram, which is replaced by a circle.
-/

open BarNatan Set

namespace FurtherNotions

open BarNatan.TangleDiagram (relabel)
open BarNatan.OrientedTangleDiagram (relabel_injective relabel_surjective)

namespace Grown

variable {s : List Bool} {b : Bool} {X Y : OrientedTangleDiagram s} {r : Fin X.regions}
  (G : Grown b X Y r)

/-- The new circle. -/
def new : Y.Strand := Curves.closed (G.loop (.inl 0))

theorem strand_injective : Function.Injective G.strand := by
  intro c c' h
  rcases c.exists_rep with ⟨x, rfl⟩ | ⟨l, rfl⟩ <;> rcases c'.exists_rep with ⟨x', rfl⟩ | ⟨l', rfl⟩
  · replace h : (Curves.thru (relabel G.cross (fun _ => 0) x) : Y.Strand) =
      Curves.thru (relabel G.cross (fun _ => 0) x') := h
    rcases Curves.eq_or_eq_of_thru Y.arcs.pair_pair h with h | h
    · exact congrArg Curves.thru (relabel_injective _ _ h).symm
    · rw [G.pair] at h
      rw [relabel_injective _ _ h]
      exact (Curves.thru_apply _).symm
  · exact absurd h.symm (Curves.closed_ne_thru _ _)
  · exact absurd h (Curves.closed_ne_thru _ _)
  · exact congrArg Curves.closed (Sum.inr_injective (G.loop.injective (Curves.closed_injective h)))

theorem strand_ne_new (c : X.Strand) : G.strand c ≠ G.new := by
  intro h
  rcases c.exists_rep with ⟨x, rfl⟩ | ⟨l, rfl⟩
  · exact Curves.closed_ne_thru _ _ h.symm
  · exact Sum.inr_ne_inl (G.loop.injective (Curves.closed_injective h))

theorem eq_new_or (c : Y.Strand) : c = G.new ∨ c ∈ range G.strand := by
  rcases c.exists_rep with ⟨x, rfl⟩ | ⟨l, rfl⟩
  · obtain ⟨x, rfl⟩ := relabel_surjective G.cross (fun _ => 0) x
    exact .inr ⟨Curves.thru x, rfl⟩
  · obtain ⟨z | l, rfl⟩ := G.loop.surjective l
    · exact .inl (congrArg (fun z => Curves.closed (G.loop (.inl z))) (Subsingleton.elim z 0))
    · exact .inr ⟨Curves.closed l, rfl⟩

theorem rightLeft_strand (c : X.Strand) :
    Y.rightLeft (G.strand c) = (X.rightLeft c).map G.region G.region := by
  rcases c.exists_rep with ⟨x, rfl⟩ | ⟨l, rfl⟩
  · show Y.rightLeft (Curves.thru (relabel G.cross (fun _ => 0) x)) = _
    rw [Y.rightLeft_thru, X.rightLeft_thru, G.start, G.pair, G.region_relabel, G.region_relabel]
    split <;> rfl
  · obtain ⟨h1, h2⟩ := (X.rightLeft_closed_eq_iff l _ _).1 rfl
    refine (Y.rightLeft_closed_eq_iff (G.loop (.inr l)) _ _).2 ⟨?_, (G.left l).trans ?_⟩
    · rw [G.sides, h1]
      rfl
    · rw [h2]

theorem rightLeft_new : Y.rightLeft G.new =
    if b then (G.region r, G.inside) else (G.inside, G.region r) := by
  have h := G.sides_new 0
  have h' := G.left_new 0
  cases b with
  | true => exact (Y.rightLeft_closed_eq_iff _ _ _).2 ⟨h, h'⟩
  | false => exact (Y.rightLeft_closed_eq_iff _ _ _).2 ⟨h.trans Sym2.eq_swap, h'⟩

theorem rim (o : Option (Fin s.length)) : Y.rim o = G.region (X.rim o) := by
  cases o with
  | none => exact G.base
  | some p => exact G.region_relabel (Sum.inl _)

end Grown

/-- A record gets one more circle when there is an injective map of its curves that keeps the ends
and the regions on the sides, and leaves out one curve. -/
theorem Grown.exists_of_strand {s : List Bool} {b : Bool} {U U' : OrientedTangleDiagram s}
    {r : Fin U.regions}
    (e : Fin U.numCrossings ≃ Fin U'.numCrossings) (f : U.Strand → U'.Strand) (n : U'.Strand)
    (g : Fin U.regions → Fin U'.regions) (i : Fin U'.regions)
    (hf : Function.Injective f) (hn : ∀ c, f c ≠ n) (hs : ∀ c, c = n ∨ c ∈ range f)
    (ho : ∀ c, U'.oddOver (e c) = U.oddOver c)
    (ht : ∀ x, U'.start (relabel e (fun _ => 0) x) = U.start x)
    (hx : ∀ x, f (Curves.thru x) = Curves.thru (relabel e (fun _ => 0) x))
    (hb : U'.base none = g (U.base none))
    (hr : ∀ c, U'.rightLeft (f c) = (U.rightLeft c).map g g)
    (hrn : U'.rightLeft n = if b then (g r, i) else (i, g r))
    (hg : Function.Injective g) (hi : ∀ a, g a ≠ i) (hc : ∀ a, a = i ∨ a ∈ range g) :
    ∃ G : Grown b U U' r, G.cross = e ∧ G.region = g ∧ G.inside = i ∧ ∀ c, G.strand c = f c := by
  have h1 : ∃ m, Curves.closed m = n := by
    rcases n.exists_rep with ⟨x, rfl⟩ | h
    · obtain ⟨x, rfl⟩ := relabel_surjective e (fun _ => 0) x
      exact absurd (hx x) (hn _)
    · exact h
  obtain ⟨m, rfl⟩ := h1
  have h2 : ∀ l, ∃ l', f (Curves.closed l) = Curves.closed l' := by
    intro l
    rcases (f (Curves.closed l)).exists_rep with ⟨x, h⟩ | ⟨l', h⟩
    · obtain ⟨x, rfl⟩ := relabel_surjective e (fun _ => 0) x
      exact absurd (hf (h.symm.trans (hx x).symm)) (Curves.closed_ne_thru l x)
    · exact ⟨l', h.symm⟩
  choose π hπ using h2
  have hl : Function.Bijective (Sum.elim (fun _ : Fin 1 => m) π) := by
    refine ⟨?_, fun l => ?_⟩
    · rintro (z | l) (z' | l') h
      · rw [Subsingleton.elim z z']
      · exact absurd ((hπ l').trans (congrArg Curves.closed (Eq.symm h))) (hn _)
      · exact absurd ((hπ l).trans (congrArg Curves.closed h)) (hn _)
      · exact congrArg Sum.inr (Curves.closed_injective (hf ((hπ l).trans
          ((congrArg Curves.closed h).trans (hπ l').symm))))
    · rcases hs (Curves.closed l) with h | ⟨c, h⟩
      · exact ⟨.inl 0, (Curves.closed_injective h).symm⟩
      · rcases c.exists_rep with ⟨x, rfl⟩ | ⟨l', rfl⟩
        · exact absurd (h.symm.trans (hx x)) (Curves.closed_ne_thru _ _)
        · exact ⟨.inr l', Curves.closed_injective ((hπ l').symm.trans h)⟩
  have hsl : ∀ l, U'.sides (π l) = (U.sides l).map g ∧ U'.left (π l) = g (U.left l) := by
    intro l
    obtain ⟨h1, h2⟩ := (U.rightLeft_closed_eq_iff l _ _).1 rfl
    have h3 := (U'.rightLeft_closed_eq_iff (π l) _ _).1
      ((congrArg U'.rightLeft (hπ l).symm).trans (hr _))
    exact ⟨h3.1.trans ((Sym2.map_mk _ _ _).symm.trans (congrArg _ h1.symm)),
      h3.2.trans (congrArg g h2.symm)⟩
  have hsn : U'.sides m = s(g r, i) ∧ U'.left m = if b then i else g r := by
    cases b with
    | true => exact (U'.rightLeft_closed_eq_iff m _ _).1 hrn
    | false =>
      have h := (U'.rightLeft_closed_eq_iff m _ _).1 hrn
      exact ⟨h.1.trans Sym2.eq_swap, h.2⟩
  refine ⟨⟨e, Equiv.ofBijective _ hl, g, i, fun x => (Curves.map_pair hx U'.arcs.pair_pair
      (relabel_injective _ _) U.arcs.pair_ne x).symm, ho, ht, fun x => ?_, hb, fun l => (hsl l).1,
      fun l => (hsl l).2, fun _ => hsn.1, fun _ => hsn.2, hg, hi, hc⟩, rfl, rfl, rfl, fun c => ?_⟩
  · rw [U'.region_eq_rightLeft, U.region_eq_rightLeft, ht, ← hx, hr]
    split <;> rfl
  · rcases c.exists_rep with ⟨x, rfl⟩ | ⟨l, rfl⟩
    · exact (hx x).symm
    · exact (hπ l).symm

/-- A retraction of a function leaves out what is not a value. -/
private theorem partialInv_eq_none {α β : Type} {f : α → β} {b : β} (h : ∀ a, f a ≠ b) :
    Function.partialInv f b = none :=
  dif_neg fun ⟨a, ha⟩ => h a ha

/-- **One more circle in one of the pieces.**  If the diagram in the hole `0` gets one more circle,
then so does the record put together from the pieces, in the region there. -/
theorem exists_grown_of_grown {d : ℕ} {ss : Fin d → List Bool} {s₀ s : List Bool}
    {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) s}
    {T : ∀ j, OrientedTangleDiagram (ss j)} {X X' : OrientedTangleDiagram s₀}
    {U U' : OrientedTangleDiagram s} (A : D.Assembly (withActive X T) U)
    (A' : D.Assembly (withActive X' T) U') {b : Bool} {r : Fin X.regions} (G₀ : Grown b X X' r) :
    ∃ G : Grown b U U' (A.innerRegion ⟨0, r⟩),
      (∀ u v, A.Share A' (Fin.cases (fun c c' => G₀.strand c = c') fun _ => Eq) u v ↔
        G.strand u = v) ∧
      (∀ a, G.region (A.innerRegion ⟨0, a⟩) = A'.innerRegion ⟨0, G₀.region a⟩) ∧
      ∀ (j : Fin d) (c : Fin (T j).numCrossings),
        G.cross (A.cross ⟨j.succ, c⟩) = A'.cross ⟨j.succ, c⟩ := by
  -- what changes in the pieces
  let ε (i) : Fin (withActive X T i).numCrossings ≃ Fin (withActive X' T i).numCrossings :=
    Fin.cases G₀.cross (fun _ => Equiv.refl _) i
  let φ (i) : (withActive X T i).Strand → (withActive X' T i).Strand :=
    Fin.cases G₀.strand (fun _ c => c) i
  let ψ (i) : Fin (withActive X T i).regions → Fin (withActive X' T i).regions :=
    Fin.cases G₀.region (fun _ c => c) i
  have hφ : ∀ i, Function.Injective (φ i) := Fin.cases G₀.strand_injective fun _ _ _ h => h
  have hψ : ∀ i, Function.Injective (ψ i) := Fin.cases G₀.injective fun _ _ _ h => h
  have hφe : ∀ i q, φ i (Curves.thru (Sum.inl q)) = Curves.thru (Sum.inl q) :=
    Fin.cases (fun _ => rfl) fun _ _ => rfl
  have hφd : ∀ i c p, φ i (Curves.thru (Sum.inr ⟨c, p⟩)) = Curves.thru (Sum.inr ⟨ε i c, p⟩) :=
    Fin.cases (fun c p => congrArg (fun p : Fin 4 =>
      (Curves.thru (Sum.inr ⟨G₀.cross c, p⟩) : X'.Strand)) (add_zero p)) fun _ _ _ => rfl
  have hψr : ∀ i o, (withActive X' T i).rim o = ψ i ((withActive X T i).rim o) :=
    Fin.cases G₀.rim fun _ _ => rfl
  have hrl : ∀ i c, (withActive X' T i).rightLeft (φ i c) =
      ((withActive X T i).rightLeft c).map (ψ i) (ψ i) :=
    Fin.cases G₀.rightLeft_strand fun _ _ => rfl
  have ho : ∀ i c, (withActive X' T i).oddOver (ε i c) = (withActive X T i).oddOver c :=
    Fin.cases G₀.oddOver fun _ _ => rfl
  have hst : ∀ i c p, (withActive X' T i).start (Sum.inr ⟨ε i c, p⟩) =
      (withActive X T i).start (Sum.inr ⟨c, p⟩) :=
    Fin.cases (fun c p => (congrArg (fun p : Fin 4 => X'.start (Sum.inr ⟨G₀.cross c, p⟩))
      (add_zero p)).symm.trans (G₀.start (Sum.inr ⟨c, p⟩))) fun _ _ _ => rfl
  -- the crossings
  let e : Fin U.numCrossings ≃ Fin U'.numCrossings :=
    A.cross.symm.trans ((Equiv.sigmaCongrRight ε).trans A'.cross)
  have he : ∀ i c, e (A.cross ⟨i, c⟩) = A'.cross ⟨i, ε i c⟩ := fun i c => by
    simp only [e, Equiv.trans_apply, Equiv.symm_apply_apply]
    rfl
  -- the curves
  obtain ⟨f, f1, f2⟩ := A.isGlued.desc A'.outer (fun x => A'.inner ⟨x.1, φ x.1 x.2⟩)
    fun x => (A'.isGlued.seam x).trans (congrArg (fun c => A'.inner ⟨x.1, c⟩) (hφe _ _).symm)
  obtain ⟨k, k1, k2⟩ := A'.isGlued.desc (fun c => some (A.outer c))
    (fun x => (Function.partialInv (φ x.1) x.2).map fun c => A.inner ⟨x.1, c⟩) fun x => by
      rw [← hφe, Function.partialInv_left (hφ _)]
      exact congrArg some (A.isGlued.seam x)
  have hkf : ∀ c, k (f c) = some c := fun c => by
    rcases A.isGlued.cover c with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · rw [f1, k1]
    · rw [f2, k2, Function.partialInv_left (hφ _)]
      rfl
  have hkn : k (A'.inner ⟨0, G₀.new⟩) = none := by
    rw [k2, partialInv_eq_none (f := φ 0) G₀.strand_ne_new]
    rfl
  -- the regions
  obtain ⟨g, g1, g2⟩ := A.isGlued_region.desc A'.outerRegion
    (fun x => A'.innerRegion ⟨x.1, ψ x.1 x.2⟩) fun x => (A'.isGlued_region.seam x).trans
      (congrArg (fun c => A'.innerRegion ⟨x.1, c⟩) (hψr _ _))
  obtain ⟨h, h1, h2⟩ := A'.isGlued_region.desc (fun c => some (A.outerRegion c))
    (fun x => (Function.partialInv (ψ x.1) x.2).map fun c => A.innerRegion ⟨x.1, c⟩) fun x => by
      rw [hψr, Function.partialInv_left (hψ _)]
      exact congrArg some (A.isGlued_region.seam x)
  have hhg : ∀ c, h (g c) = some c := fun c => by
    rcases A.isGlued_region.cover c with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · rw [g1, h1]
    · rw [g2, h2, Function.partialInv_left (hψ _)]
      rfl
  have hhi : h (A'.innerRegion ⟨0, G₀.inside⟩) = none := by
    rw [h2, partialInv_eq_none (f := ψ 0) G₀.ne_inside]
    rfl
  obtain ⟨G, hG, hGr, -, hGs⟩ := Grown.exists_of_strand (b := b) (r := A.innerRegion ⟨0, r⟩) e f
    (A'.inner ⟨0, G₀.new⟩) g (A'.innerRegion ⟨0, G₀.inside⟩)
    (fun c c' hc => Option.some_injective _ ((hkf c).symm.trans ((congrArg k hc).trans (hkf c'))))
    (fun c hc => Option.some_ne_none c ((hkf c).symm.trans ((congrArg k hc).trans hkn)))
    (fun c => by
      rcases A'.isGlued.cover c with ⟨x, rfl⟩ | ⟨⟨i, x⟩, rfl⟩
      · exact .inr ⟨_, f1 x⟩
      · induction i using Fin.cases with
        | zero =>
          rcases G₀.eq_new_or x with rfl | ⟨x, rfl⟩
          · exact .inl rfl
          · exact .inr ⟨_, f2 ⟨0, x⟩⟩
        | succ j => exact .inr ⟨_, f2 ⟨j.succ, x⟩⟩)
    (fun c => by
      obtain ⟨⟨i, c⟩, rfl⟩ := A.cross.surjective c
      rw [he, A'.oddOver_cross, A.oddOver_cross]
      exact ho i c)
    (fun x => by
      rcases x with q | ⟨c, p⟩
      · exact (U'.start_outer q).trans (U.start_outer q).symm
      · obtain ⟨⟨i, c⟩, rfl⟩ := A.cross.surjective c
        show U'.start (Sum.inr ⟨e (A.cross ⟨i, c⟩), p + 0⟩) = _
        rw [he, A'.start_cross, A.start_cross, add_zero]
        exact hst i c p)
    (fun x => by
      rcases x with q | ⟨c, p⟩
      · show f (Curves.thru (Sum.inl q)) = Curves.thru (Sum.inl q)
        rw [← A.outer_end, f1, A'.outer_end]
      · obtain ⟨⟨i, c⟩, rfl⟩ := A.cross.surjective c
        show f _ = (Curves.thru (Sum.inr ⟨e (A.cross ⟨i, c⟩), p + 0⟩) : U'.Strand)
        rw [he, add_zero, ← A.inner_dart, f2, ← A'.inner_dart]
        exact congrArg (fun c => A'.inner ⟨i, c⟩) (hφd i c p))
    (by rw [A'.base_none, A.base_none, g1])
    (fun c => by
      rcases A.isGlued.cover c with ⟨x, rfl⟩ | ⟨⟨i, x⟩, rfl⟩
      · rw [f1, A'.rightLeft_outer, A.rightLeft_outer]
        exact Prod.ext (g1 _).symm (g1 _).symm
      · rw [f2, A'.rightLeft_inner, A.rightLeft_inner, hrl]
        exact Prod.ext (g2 ⟨i, _⟩).symm (g2 ⟨i, _⟩).symm)
    (by
      refine (A'.rightLeft_inner 0 G₀.new).trans ?_
      refine (congrArg (Prod.map _ _) G₀.rightLeft_new).trans ?_
      have hr : g (A.innerRegion ⟨0, r⟩) = A'.innerRegion ⟨0, G₀.region r⟩ := g2 ⟨0, r⟩
      rw [hr]
      cases b <;> rfl)
    (fun c c' hc => Option.some_injective _ ((hhg c).symm.trans ((congrArg h hc).trans (hhg c'))))
    (fun c hc => Option.some_ne_none c ((hhg c).symm.trans ((congrArg h hc).trans hhi)))
    (fun c => by
      rcases A'.isGlued_region.cover c with ⟨x, rfl⟩ | ⟨⟨i, x⟩, rfl⟩
      · exact .inr ⟨_, g1 x⟩
      · induction i using Fin.cases with
        | zero =>
          rcases G₀.cover x with rfl | ⟨x, rfl⟩
          · exact .inl rfl
          · exact .inr ⟨_, g2 ⟨0, x⟩⟩
        | succ j => exact .inr ⟨_, g2 ⟨j.succ, x⟩⟩)
  refine ⟨G, fun u v => ⟨?_, ?_⟩, fun a => hGr ▸ g2 ⟨0, a⟩, fun j c => hG ▸ he j.succ c⟩
  · rintro (⟨c, rfl, rfl⟩ | ⟨i, c, c', hc, rfl, rfl⟩)
    · exact (hGs _).trans (f1 c)
    · rw [hGs, f2]
      induction i using Fin.cases with
      | zero => exact congrArg (fun c => A'.inner ⟨0, c⟩) hc
      | succ j => exact congrArg (fun c => A'.inner ⟨j.succ, c⟩) hc
  · rintro rfl
    rw [hGs]
    rcases A.isGlued.cover u with ⟨x, rfl⟩ | ⟨⟨i, x⟩, rfl⟩
    · exact .inl ⟨x, rfl, (f1 x).symm⟩
    · refine .inr ⟨i, x, φ i x, ?_, rfl, (f2 ⟨i, x⟩).symm⟩
      induction i using Fin.cases with
      | zero => rfl
      | succ j => rfl

/-- A circle is the empty diagram with one more circle. -/
def grownCircle (b : Bool) : Grown b (OrientedTangleDiagram.circles 0 Fin.elim0)
    (OrientedTangleDiagram.circles 1 fun _ => b) (0 : Fin 1) where
  cross := Equiv.refl (Fin 0)
  loop := Equiv.sumEmpty (Fin 1) (Fin 0)
  region _ := (0 : Fin 2)
  inside := (1 : Fin 2)
  pair x := by rcases x with q | x <;> [exact q.elim0; exact x.1.elim0]
  oddOver c := c.elim0
  start x := by rcases x with q | x <;> [exact q.elim0; exact x.1.elim0]
  region_relabel x := by rcases x with q | x <;> [exact q.elim0; exact x.1.elim0]
  base := rfl
  sides l := l.elim0
  left l := l.elim0
  sides_new z := by cases b <;> decide +revert
  left_new z := by cases b <;> decide +revert
  injective := fun _ _ _ => Subsingleton.elim (α := Fin 1) _ _
  ne_inside _ := (by decide : (0 : Fin 2) ≠ 1)
  cover a := (em (a = (1 : Fin 2))).imp_right fun h =>
    ⟨(0 : Fin 1), (by decide : ∀ a : Fin 2, a ≠ 1 → 0 = a) a h⟩

/-- The record of a composite diagram gets one more circle when the empty diagram in the hole `0` is
replaced by a circle. -/
theorem exists_grown {d : ℕ} {ss : Fin d → List Bool} {s : List Bool}
    {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [] ss) s}
    {T : ∀ j, OrientedTangleDiagram (ss j)} {U U' : OrientedTangleDiagram s} {b : Bool}
    (A : D.Assembly (withActive (OrientedTangleDiagram.circles 0 Fin.elim0) T) U)
    (A' : D.Assembly (withActive (OrientedTangleDiagram.circles 1 fun _ => b) T) U') :
    ∃ (r : Fin U.regions) (G : Grown b U U' r),
      (∀ u v, A.Share A' (Fin.cases (fun _ _ => False) fun _ => Eq) u v ↔ G.strand u = v) ∧
        ∀ (j : Fin d) (c : Fin (T j).numCrossings),
          G.cross (A.cross ⟨j.succ, c⟩) = A'.cross ⟨j.succ, c⟩ := by
  obtain ⟨G, h, -, h'⟩ := exists_grown_of_grown A A' (grownCircle b)
  have hR : (fun _ _ => False) = fun c c' => (grownCircle b).strand c = c' := funext fun c => by
    rcases c.exists_rep with ⟨q | c, -⟩ | ⟨l, -⟩
    · exact q.elim0
    · exact c.1.elim0
    · exact l.elim0
  exact ⟨_, G, fun u v => (Iff.of_eq (congrArg (fun R => A.Share A' (Fin.cases R fun _ => Eq) u v)
    hR)).trans (h u v), h'⟩

end FurtherNotions
