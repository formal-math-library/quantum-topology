/-
The smoothings of the crossing in the disc of the proofs, and the official ones.
-/
import Canon.Lemmas.Links2.Proofs.FourPointDisc.Crossing
import Canon.Lemmas.Links2.Proofs.MarkedSurface.Crossingless
import Canon.Other.Proofs.Lemmas.Skein.MarkedDisc.Crossing

/-!
# The smoothings of the crossing in the disc with four marked points

In the proofs the two smoothings of the crossing of the two diameters are the diagrams
`smoothingDiagram η`, for the two signs `η`.  Officially a smoothing is any multicurve without
crossings whose arcs join the marked points in one of the two ways.  The official smoothings with
the sign `ε` are the diagrams without crossings which join the same marked points as
`smoothingDiagram (-ε)`.

## Main results

* `Published2.Links.FourPointDisc.isSmoothing_iff`: the official smoothings.
* `Published2.Links.FourPointDisc.isSmoothing_smoothingDiagram`: the diagram `smoothingDiagram η`
  is one of them.
* `Published2.Links.FourPointDisc.isSmoothing_toMulticurveLink_iff`: the same for the link
  `smoothingLink η`.
-/

noncomputable section

open Set Skein Skein.HomotopicMulticurves
open Canon (discSurface planePoint)
open Canon.SmoothDisc (clamp)
open Canon.discSurface
open Canon.MarkedSurface (Link CurveDiagram paramDomain endParam)
open Published2.Links.MarkedSurface
open scoped Manifold ContDiff

namespace Published2.Links.FourPointDisc

attribute [local instance] finrank_plane

/-- A finite family has the two members `x` and `y` exactly if its index set has two elements, one
for each of them. -/
theorem map_univ_eq_pair_iff {α : Type*} {n : ℕ} {f : Fin n → α} {x y : α} :
    Finset.univ.val.map f = {x, y} ↔ ∃ e : Fin 2 ≃ Fin n, f (e 0) = x ∧ f (e 1) = y := by
  have key (e : Fin 2 ≃ Fin n) : Finset.univ.val.map f = {f (e 0), f (e 1)} := by
    rw [← Multiset.map_univ_val_equiv e, Multiset.map_map]
    rfl
  refine ⟨fun h => ?_, fun ⟨e, hx, hy⟩ => by rw [key e, hx, hy]⟩
  have hn : n = 2 := by simpa using congrArg Multiset.card h
  have h' := (key (finCongr hn.symm)).symm.trans h
  rcases Multiset.cons_eq_cons.1 h' with ⟨h0, h1⟩ | ⟨-, t, h0, h1⟩
  · exact ⟨_, h0, Multiset.singleton_inj.1 h1⟩
  · obtain ⟨h2, rfl⟩ := (Multiset.singleton_eq_cons_iff _).1 h0
    exact ⟨(Equiv.swap 0 1).trans (finCongr hn.symm), by simpa using h2,
      by simpa using (Multiset.singleton_inj.1 h1).symm⟩

variable {D : CurveDiagram (discSurface cardinalPoints)}

/-- The arcs of `smoothingDiagram η` join `1` with `-η i` and `-1` with `η i`. -/
theorem ends_smoothingDiagram {η : ℝ} (hη : η = 1 ∨ η = -1) :
    toComplex ((smoothingDiagram η hη).curve (0 : Fin 2) 0) = -η * Complex.I ∧
    toComplex ((smoothingDiagram η hη).curve (0 : Fin 2) 1) = 1 ∧
    toComplex ((smoothingDiagram η hη).curve (1 : Fin 2) 0) = -1 ∧
    toComplex ((smoothingDiagram η hη).curve (1 : Fin 2) 1) = η * Complex.I := by
  have h (ε : ℝ) (b : Bool) := smoothArc_end (ε := ε) (η := η)
    (by rcases hη with rfl | rfl <;> norm_num) b
  have key (ε : ℝ) (b : Bool) (x y : ℝ) (he : smoothArc η ε (endParam b) = planePoint x y)
      (hxy : x ^ 2 + y ^ 2 ≤ 1) : toComplex (clamp (smoothArc η ε (endParam b))) = ⟨x, y⟩ := by
    rw [he]
    exact toComplex_point hxy
  have h1 : η ^ 2 ≤ 1 := by rcases hη with rfl | rfl <;> norm_num
  refine ⟨(key 1 false 0 (-η) ?_ ?_).trans ?_, (key 1 true 1 0 ?_ ?_).trans ?_,
    (key (-1) false (-1) 0 ?_ ?_).trans ?_, (key (-1) true 0 η ?_ ?_).trans ?_⟩
  all_goals first
    | nlinarith
    | (rw [h]; norm_num)
    | simp [Complex.ext_iff]

/-- The marked points joined by a curve of a diagram. -/
def joins (D : CurveDiagram (discSurface cardinalPoints)) (k : Fin D.numCurves) :
    Set (discSurface cardinalPoints).carrier :=
  {D.curve k 0, D.curve k 1}

/-- The coordinates of the points which a curve joins. -/
theorem coord_ends (k : Fin D.numCurves) :
    ({(discCoord.coord ((markedCurve D k).toFun 0) : ℂ),
      (discCoord.coord ((markedCurve D k).toFun 1) : ℂ)} : Set ℂ) = toComplex '' joins D k := by
  have h (b : Bool) : endParam b ∈ paramDomain (D.isArc k) := by
    cases D.isArc k
    exacts [trivial, Canon.MarkedSurface.endParam_mem_paramDomain b]
  rw [markedCurve_apply (t := 0) (h false), markedCurve_apply (t := 1) (h true)]
  exact (image_pair toComplex _ _).symm

/-- **The official smoothings** with the sign `-η` are the diagrams without crossings whose two
curves join the same marked points as those of `smoothingDiagram η`. -/
theorem isSmoothing_iff {η : ℝ} (hη : η = 1 ∨ η = -1) {ε : ℤˣ} (hε : ((ε : ℤ) : ℝ) = -η) :
    discCoord.IsSmoothing ε (multicurve D) ↔ D.IsCrossingless ∧
      ∃ e : Fin 2 ≃ Fin D.numCurves, ∀ k : Fin 2,
        joins D (e k) = joins (smoothingDiagram η hη) k := by
  obtain ⟨h1, h2, h3, h4⟩ := ends_smoothingDiagram hη
  have hε' : ((ε : ℤ) : ℂ) = -η := by exact_mod_cast congrArg (fun r : ℝ => (r : ℂ)) hε
  have e0 : toComplex '' joins (smoothingDiagram η hη) (0 : Fin 2) = {1, ε * Complex.I} := by
    refine (image_pair _ _ _).trans ?_
    rw [h1, h2, hε', pair_comm]
  have e1 : toComplex '' joins (smoothingDiagram η hη) (1 : Fin 2) = {-1, -ε * Complex.I} := by
    refine (image_pair _ _ _).trans ?_
    rw [h3, h4, hε', neg_neg]
  refine and_congr isCrossingless_iff.symm ?_
  constructor
  · rintro ⟨x, y, hX, hx, hy⟩
    obtain ⟨e, rfl, rfl⟩ := map_univ_eq_pair_iff.1 hX
    rw [coord_ends] at hx hy
    exact ⟨e, Fin.forall_fin_two.2 ⟨toComplex_injective.image_injective (hx.trans e0.symm),
      toComplex_injective.image_injective (hy.trans e1.symm)⟩⟩
  · rintro ⟨e, he⟩
    refine ⟨_, _, map_univ_eq_pair_iff.2 ⟨e, rfl, rfl⟩, ?_, ?_⟩
    · rw [coord_ends, he]
      exact e0
    · rw [coord_ends, he]
      exact e1

/-- The smoothings have no crossing. -/
theorem isCrossingless_smoothingDiagram {η : ℝ} (hη : η = 1 ∨ η = -1) :
    (smoothingDiagram η hη).IsCrossingless := by
  have hI {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : s ∈ paramDomain true := Ioo_subset_Icc_self hs
  have key : ∀ i j : Fin 2, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1,
      ![smoothArc η 1, smoothArc η (-1)] i s = ![smoothArc η 1, smoothArc η (-1)] j t →
        i = j ∧ ∃ k : ℤ, t = s + k := by
    refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun s hs t ht e => ⟨rfl, 0, ?_⟩,
      fun s hs t ht e => absurd e (smoothArc_ne hη hs ht)⟩, Fin.forall_fin_two.2
        ⟨fun s hs t ht e => absurd e.symm (smoothArc_ne hη ht hs), fun s hs t ht e => ⟨rfl, 0, ?_⟩⟩⟩
    · simpa using ((isPlaneArc_smoothArc hη (.inl rfl)).injOn hs ht e).symm
    · simpa using ((isPlaneArc_smoothArc hη (.inr rfl)).injOn hs ht e).symm
  exact fun i j s hs t ht e => key i j s hs t ht
    ((smoothing_isPlane η hη).eq_of_clamp_eq (i := i) (j := j) (hI hs) (hI ht) e)

/-- **The diagram `smoothingDiagram η` is the official smoothing** with the sign `-η`. -/
theorem isSmoothing_smoothingDiagram {η : ℝ} (hη : η = 1 ∨ η = -1) {ε : ℤˣ}
    (hε : ((ε : ℤ) : ℝ) = -η) : discCoord.IsSmoothing ε (multicurve (smoothingDiagram η hη)) :=
  (isSmoothing_iff hη hε).2
    ⟨isCrossingless_smoothingDiagram hη, Equiv.refl (Fin 2), fun _ => rfl⟩

/-! ### Smoothings as links -/

/-- The curves of the official link of a link of the proofs are those of its diagram. -/
theorem curves_toMulticurveLink (L : Link (discSurface cardinalPoints)) :
    (toMulticurveLink L).curves = multicurve L.toCurveDiagram := by
  refine congrArg (Multiset.map · (Finset.univ : Finset (Fin L.numCurves)).val)
    (funext fun i => Subtype.ext (Prod.ext rfl ?_))
  show officialCurve _ _ = extended _ _
  cases L.isArc i <;> rfl

/-- The arcs of a smoothing have four different end points. -/
theorem end_eq_iff {η : ℝ} (hη : η = 1 ∨ η = -1) {e : Fin 2 ≃ Fin D.numCurves}
    (he : ∀ k : Fin 2, joins D (e k) = joins (smoothingDiagram η hη) k) {i j : Fin 2} {a b : Bool}
    (h : D.curve (e i) (endParam a) = D.curve (e j) (endParam b)) : i = j ∧ a = b := by
  obtain ⟨h1, h2, h3, h4⟩ := ends_smoothingDiagram hη
  have hP : ∀ k : Fin 2, toComplex '' joins D (e k) =
      {![-η * Complex.I, -1] k, ![1, η * Complex.I] k} := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> rw [he] <;> refine (image_pair _ _ _).trans ?_
    · rw [h1, h2]
      rfl
    · rw [h3, h4]
      rfl
  have hm (k : Fin 2) (c : Bool) : toComplex (D.curve (e k) (endParam c)) ∈
      toComplex '' joins D (e k) := mem_image_of_mem _ (by cases c; exacts [.inl rfl, .inr rfl])
  have hij : i = j := by
    have hi := hm i a
    have hj := hm j b
    rw [← h, hP] at hj
    rw [hP] at hi
    generalize toComplex (D.curve (e i) (endParam a)) = z at hi hj
    revert i j
    simp only [Fin.forall_fin_two, mem_insert_iff, mem_singleton_iff]
    refine ⟨⟨fun _ _ _ => trivial, ?_⟩, ?_, fun _ _ _ => trivial⟩ <;>
      rcases hη with rfl | rfl <;> rintro - (rfl | rfl) (h | h) <;>
      norm_num [Complex.ext_iff] at h
  subst hij
  refine ⟨rfl, ?_⟩
  by_contra hab
  have hs : joins D (e i) = {D.curve (e i) 0} := by
    have : D.curve (e i) 1 = D.curve (e i) 0 := by
      cases a <;> cases b <;> first | exact absurd rfl hab | exact h | exact h.symm
    rw [joins, this, pair_eq_singleton]
  have hx : ({toComplex (D.curve (e i) 0)} : Set ℂ) = _ :=
    image_singleton.symm.trans ((congrArg (toComplex '' ·) hs).symm.trans (hP i))
  have h5 := hx.ge (.inl rfl)
  have h6 := hx.ge (.inr rfl)
  have h7 := (mem_singleton_iff.1 h5).trans (mem_singleton_iff.1 h6).symm
  clear h h1 h2 h3 h4 he hP hm hs hx h5 h6
  revert i
  rw [Fin.forall_fin_two]
  rcases hη with rfl | rfl <;> norm_num [Complex.ext_iff]

/-- **Links on a smoothing.**  The official link of a link `L` of the proofs is on the official
smoothing with the sign `-η` exactly if `L` has no crossing, joins the same marked points as
`smoothingLink η` and has the same crossing data, which are none. -/
theorem isSmoothing_toMulticurveLink_iff {L : Link (discSurface cardinalPoints)} {η : ℝ}
    (hη : η = 1 ∨ η = -1) {ε : ℤˣ} (hε : ((ε : ℤ) : ℝ) = -η) :
    discCoord.IsSmoothing ε (toMulticurveLink L).curves ↔ L.IsCrossingless ∧
      L.IsOver = (smoothingLink η hη).IsOver ∧ ∃ e : Fin 2 ≃ Fin L.numCurves, ∀ k : Fin 2,
        joins L.toCurveDiagram (e k) = joins (smoothingLink η hη).toCurveDiagram k := by
  rw [curves_toMulticurveLink, isSmoothing_iff hη hε]
  refine and_congr_right fun hc => ⟨fun ⟨e, he⟩ => ⟨?_, e, he⟩, fun h => h.2⟩
  funext p u v
  refine propext (iff_of_false ?_ (Canon.MarkedSurface.Link.not_isOver_of_const (r := 0)
    fun _ _ => rfl))
  rintro ⟨i, s, hs, j, t, ht, his, hjt, hlt, -, -⟩
  by_cases hp : p ∈ (discSurface cardinalPoints).marked
  · obtain ⟨-, a, rfl⟩ := (L.isTransverse.mem_marked_iff hs).1 (his ▸ hp)
    obtain ⟨-, b, rfl⟩ := (L.isTransverse.mem_marked_iff ht).1 (hjt ▸ hp)
    obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := e.surjective j
    obtain ⟨rfl, rfl⟩ := end_eq_iff hη he (his.trans hjt.symm)
    exact lt_irrefl _ hlt
  · have hin {k : Fin L.numCurves} {r : ℝ} (hr : r ∈ paramDomain (L.isArc k))
        (hk : L.curve k r = p) : r ∈ Canon.MarkedSurface.innerDomain (L.isArc k) :=
      (Canon.MarkedSurface.mem_innerDomain_or_eq_endParam hr).resolve_right fun h =>
        hp (hk ▸ (L.isTransverse.mem_marked_iff hr).2 h)
    have h1 := hin hs his
    have h2 := hin ht hjt
    obtain ⟨rfl, k, rfl⟩ := hc i j s h1 t h2 (his.trans hjt.symm)
    cases hi : L.isArc i
    · have := (L.periodic_height i hi).int_mul k s
      rw [mul_one] at this
      exact hlt.ne this
    · rw [hi] at h1 h2
      have h3 : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [h1.1, h2.2]
      have h4 : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith [h1.2, h2.1]
      rw [Int.cast_lt] at h3 h4
      obtain rfl : k = 0 := by omega
      simp at hlt

end Published2.Links.FourPointDisc
