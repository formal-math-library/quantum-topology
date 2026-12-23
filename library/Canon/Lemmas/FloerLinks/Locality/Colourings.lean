/-
Lemmas only: the colourings of the realisations of a piece in two contexts.
-/
import Canon.Lemmas.FloerLinks.Locality.Basic
import Canon.Lemmas.FloerLinks.TangleMaps.Realisations

/-!
# Colourings in two contexts

A colouring of a piece of foam in one context gives the triangles over the disc their pigments in
the other context, and the walls there take those of the webs.  This is a colouring, the only one
that agrees on twins, and it has the same numerator, as all dots are over the disc.

## Main results

* `FloerLinks.Locality.exists_twinColouring_of_bottom`: a colouring is carried over.
* `FloerLinks.Locality.IsContext.existsUnique_twinColouring`: the colouring on the other side.
* `FloerLinks.Locality.numerator_eq_of_isTwinColouring`: twins have one numerator.
* `FloerLinks.Locality.IsContext.exists_colouringEquiv`: **the colourings correspond.**
-/

open GlFoam GlFoam.Triangulation GlFoam.FoamBetween FoamCat FloerLinks.OneLine Set

noncomputable section

namespace FloerLinks.Locality

set_option maxSynthPendingDepth 3

variable {N : ℕ} {Γ Γ' Δ Δ' : PlaneWeb} {U : Set (ℝ × ℝ)} {W : FoamBetween Γ Γ'}
  {V : FoamBetween Δ Δ'}

/-- The side whose thickness is that of two others along its binding is the thick one. -/
theorem eq_thick_of_sum {F : Foam ((ℝ × ℝ) × ℝ)} {d x a b : F.Side}
    (hd : IsThick F.vertex F.prev d) (hx : edge F.vertex x = edge F.vertex d)
    (ha : edge F.vertex a = edge F.vertex d) (hb : edge F.vertex b = edge F.vertex d)
    (hxa : x ≠ a) (hxb : x ≠ b) (hab : a ≠ b)
    (hsum : F.thickness (F.facet x.1) = F.thickness (F.facet a.1) + F.thickness (F.facet b.1)) :
    x = d ∧ ((a = F.prev d ∧ b = F.prev (F.prev d)) ∨ (a = F.prev (F.prev d) ∧ b = F.prev d)) := by
  have hmem : ∀ {w : F.Side}, edge F.vertex w = edge F.vertex d →
      w = d ∨ w = F.prev d ∨ w = F.prev (F.prev d) := fun {w} hw => by
    have h : w ∈ sidesAlong F.vertex d := Foam.mem_sidesAlong.2 hw
    simpa [(Foam.sidesAlong_of_binding hd.1).2.2.2] using h
  have hflow : F.thickness (F.facet (F.prev d).1) + F.thickness (F.facet (F.prev (F.prev d)).1) =
      F.thickness (F.facet d.1) := (F.flow d hd).symm
  have hpos := fun w : F.Side => F.thickness_pos (F.facet w.1)
  have := hpos d; have := hpos (F.prev d); have := hpos (F.prev (F.prev d))
  rcases hmem hx with rfl | rfl | rfl <;> rcases hmem ha with rfl | rfl | rfl <;>
    rcases hmem hb with rfl | rfl | rfl <;> first
      | exact absurd rfl hxa
      | exact absurd rfl hxb
      | exact absurd rfl hab
      | exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
      | exact ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
      | omega

/-- At a vertex the pigments of the thick segment are those of the two others, which share none. -/
theorem colouring_split {γ : Fin Γ.numEdges → Finset (Fin N)} (hγ : Γ.IsColouring γ) {p : ℝ × ℝ}
    (hc : (Γ.segmentsThrough p).card = 3) :
    ∃ a b c, a ∈ Γ.segmentsThrough p ∧ b ∈ Γ.segmentsThrough p ∧ c ∈ Γ.segmentsThrough p ∧
      γ a ≠ γ b ∧ γ a ≠ γ c ∧ γ b ≠ γ c ∧ γ b ∪ γ c = γ a ∧
      Γ.thickness a = Γ.thickness b + Γ.thickness c := by
  obtain ⟨a, b, c, hA, hab, hbc, hac, hor, hth⟩ := PlaneWeb.exists_split hc
  have hall : ∀ y, (Γ.tail y = p ∨ Γ.head y = p) → y = a ∨ y = b ∨ y = c := fun y hy => by
    simpa [hA] using PlaneWeb.mem_segmentsThrough.2 hy
  have h₁ := Γ.tail_ne_head a
  have h₂ := Γ.tail_ne_head b
  have h₃ := Γ.tail_ne_head c
  have hu : γ b ∪ γ c = γ a := by
    ext i
    rw [Finset.mem_union]
    rcases hor with ⟨ha, hb, hc'⟩ | ⟨ha, hb, hc'⟩
    · constructor
      · intro h
        obtain ⟨y, hy, hi⟩ := (hγ.2.2.2 p i).1 (h.elim (fun h => ⟨b, hb, h⟩) fun h => ⟨c, hc', h⟩)
        rcases hall y (Or.inl hy) with rfl | rfl | rfl
        exacts [hi, absurd (hy.trans hb.symm) h₂, absurd (hy.trans hc'.symm) h₃]
      · intro h
        obtain ⟨y, hy, hi⟩ := (hγ.2.2.2 p i).2 ⟨a, ha, h⟩
        rcases hall y (Or.inr hy) with rfl | rfl | rfl
        exacts [absurd (ha.trans hy.symm) h₁, Or.inl hi, Or.inr hi]
    · constructor
      · intro h
        obtain ⟨y, hy, hi⟩ := (hγ.2.2.2 p i).2 (h.elim (fun h => ⟨b, hb, h⟩) fun h => ⟨c, hc', h⟩)
        rcases hall y (Or.inr hy) with rfl | rfl | rfl
        exacts [hi, absurd (hb.trans hy.symm) h₂, absurd (hc'.trans hy.symm) h₃]
      · intro h
        obtain ⟨y, hy, hi⟩ := (hγ.2.2.2 p i).1 ⟨a, ha, h⟩
        rcases hall y (Or.inl hy) with rfl | rfl | rfl
        exacts [absurd (hy.trans ha.symm) h₁, Or.inl hi, Or.inr hi]
  have hdisj : Disjoint (γ b) (γ c) := by
    rcases hor with ⟨-, hb, hc'⟩ | ⟨-, hb, hc'⟩
    exacts [hγ.2.1 b c hbc (hb.trans hc'.symm), hγ.2.2.1 b c hbc (hb.trans hc'.symm)]
  have := Γ.thickness_pos b
  have := Γ.thickness_pos c
  refine ⟨a, b, c, by simp [hA], by simp [hA], by simp [hA], fun h => ?_, fun h => ?_, fun h => ?_,
    hu, hth⟩
  · have := congrArg Finset.card h
    rw [hγ.1, hγ.1] at this
    omega
  · have := congrArg Finset.card h
    rw [hγ.1, hγ.1] at this
    omega
  · rw [h, disjoint_self, Finset.bot_eq_empty, ← Finset.card_eq_zero, hγ.1] at hdisj
    omega

/-- Over two triangles of the walls along one edge the web has one set of pigments, unless the
edge is upright over a vertex off the disc. -/
theorem eq_or_upright (hW : HasWalls U W) (hU : StrictConvex ℝ U) (hΓ : IsArcEnd U Γ)
    {γ : Fin Γ.numEdges → Finset (Fin N)} (hγ : Γ.IsColouring γ)
    {P : Fin W.numTriangles → Finset (Fin N)} (hP : ∀ t e, IsOver U W t e → P t = γ e)
    {z z' : W.toFoam.Side} (hz : ¬ IsLocal U W z.1) (hz' : ¬ IsLocal U W z'.1)
    (he : edge W.vertex z' = edge W.vertex z) :
    P z'.1 = P z.1 ∨ ∃ p ∉ U, (tail W.vertex z).1 = p ∧ (head W.vertex z).1 = p ∧
      (Γ.segmentsThrough p).card = 3 := by
  classical
  have hends : ∀ {g : Fin Γ.numEdges} {p : ℝ × ℝ}, (p = Γ.tail g ∨ p = Γ.head g) →
      g ∈ Γ.segmentsThrough p := fun h =>
    PlaneWeb.mem_segmentsThrough.2 (h.imp Eq.symm Eq.symm)
  by_cases hup : (head W.vertex z).1 = (tail W.vertex z).1
  · set p := (tail W.vertex z).1
    have hp' : (tail W.vertex z').1 = p := by
      rcases Foam.ends_of_edge_eq he with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h, hup, p]
    obtain ⟨e, ho, hpe⟩ := exists_isOver_segment hW hU (exists_of_not_isLocal hz)
      (subset_convexHull ℝ _ (mem_range_self z.2))
    obtain ⟨e', ho', hpe'⟩ := exists_isOver_segment hW hU (exists_of_not_isLocal hz')
      (subset_convexHull ℝ _ (mem_range_self z'.2))
    replace hpe : p ∈ segment ℝ (Γ.tail e) (Γ.head e) := hpe
    rw [show (W.vertex z'.1 z'.2).1 = p from hp'] at hpe'
    rw [hP _ _ ho, hP _ _ ho']
    by_cases hpU : p ∈ U
    · exact Or.inl (colour_eq_through hΓ hγ hpU (hΓ.notMem_interior (ho.outer hW) hpe) hpe' hpe)
    by_cases hee : e' = e
    · exact Or.inl (by rw [hee])
    obtain ⟨h₁, h₂⟩ := Γ.meet e' e hee ⟨hpe', hpe⟩
    rcases PlaneWeb.card_segmentsThrough (hends h₂) with hc | hc
    · exact Or.inl (hγ.eq_of_card_two (hends h₂) hc e' (hends h₁))
    · exact Or.inr ⟨p, hpU, rfl, hup, hc⟩
  · left
    set a := (tail W.vertex z).1
    set b := (head W.vertex z).1
    have hfin : {l : ℝ | AffineMap.lineMap a b l ∈ range Γ.tail ∪ range Γ.head}.Finite :=
      ((Set.finite_range _).union (Set.finite_range _)).preimage
        ((AffineMap.lineMap_injective ℝ (Ne.symm hup)).injOn)
    obtain ⟨l, hl, hlv⟩ := ((Ioo_infinite (zero_lt_one' ℝ)).sdiff hfin).nonempty
    set X := (1 - l) • tail W.vertex z + l • head W.vertex z
    have hX : X ∈ convexHull ℝ (range (W.vertex z.1)) :=
      convex_convexHull ℝ _ (subset_convexHull ℝ _ (mem_range_self z.2))
        (subset_convexHull ℝ _ (mem_range_self (z.2 + 1))) (by linarith [hl.2]) hl.1.le (by ring)
    have hX' : X ∈ convexHull ℝ (range (W.vertex z'.1)) := by
      rcases Foam.ends_of_edge_eq he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact convex_convexHull ℝ _ (subset_convexHull ℝ (range (W.vertex z'.1)) ⟨z'.2, h₁⟩)
          (subset_convexHull ℝ (range (W.vertex z'.1)) ⟨z'.2 + 1, h₂⟩) (by linarith [hl.2]) hl.1.le
          (by ring)
      · exact convex_convexHull ℝ _ (subset_convexHull ℝ (range (W.vertex z'.1)) ⟨z'.2 + 1, h₂⟩)
          (subset_convexHull ℝ (range (W.vertex z'.1)) ⟨z'.2, h₁⟩) (by linarith [hl.2]) hl.1.le
          (by ring)
    obtain ⟨e, ho, hpe⟩ := exists_isOver_segment hW hU (exists_of_not_isLocal hz) hX
    obtain ⟨e', ho', hpe'⟩ := exists_isOver_segment hW hU (exists_of_not_isLocal hz') hX'
    rw [hP _ _ ho, hP _ _ ho']
    by_contra hne
    have hee : e' ≠ e := fun h => hne (by rw [h])
    obtain ⟨h₁, -⟩ := Γ.meet e' e hee ⟨hpe', hpe⟩
    refine hlv (show AffineMap.lineMap a b l ∈ range Γ.tail ∪ range Γ.head from ?_)
    rw [show AffineMap.lineMap a b l = X.1 by
      simp [X, a, b, AffineMap.lineMap_apply_module]]
    exact h₁.imp (fun h => ⟨e', h.symm⟩) fun h => ⟨e', h.symm⟩

/-- Twin sides make twin triangles. -/
theorem exists_rotate_of_isTwin {s : W.toFoam.Side} {s' : V.toFoam.Side} (h : IsTwin W V s s') :
    ∃ r, ∀ k, V.vertex s'.1 (k + r) = W.vertex s.1 k := by
  obtain ⟨t, i⟩ := s
  obtain ⟨t', j⟩ := s'
  obtain ⟨h₁, h₂, h₃⟩ := h
  refine ⟨j - i, fun k => ?_⟩
  rcases (show k = i ∨ k = i + 1 ∨ k = i + 2 by omega) with rfl | rfl | rfl
  · rw [add_sub_cancel]; exact h₁
  · rw [show i + 1 + (j - i) = j + 1 by abel]; exact h₂
  · rw [show i + 2 + (j - i) = j + 2 by abel]; exact h₃

/-- Twin triangles make twin sides. -/
theorem isTwin_of_rotate {t : Fin W.numTriangles} {t' : Fin V.numTriangles} {r : Fin 3}
    (hr : ∀ k, V.vertex t' (k + r) = W.vertex t k) (k : Fin 3) : IsTwin W V (t, k) (t', k + r) := by
  refine ⟨hr k, ?_, ?_⟩
  · change V.vertex t' (k + r + 1) = W.vertex t (k + 1)
    rw [add_right_comm]; exact hr _
  · change V.vertex t' (k + r + 2) = W.vertex t (k + 2)
    rw [add_right_comm]; exact hr _

/-- Agreeing on twins is symmetric. -/
theorem IsTwinColouring.symm {y : Colouring N W.toFoam} {y' : Colouring N V.toFoam}
    (h : IsTwinColouring U y y') : IsTwinColouring U y' y := fun t t' ht ⟨r, hr⟩ =>
  (h t' t (fun i => by rw [← sub_add_cancel i r, hr]; exact ht _)
    ⟨-r, fun k => by rw [← hr (k + -r), neg_add_cancel_right]⟩).symm

/-- Colourings are given by their pigments. -/
theorem colouring_ext {F : Foam ((ℝ × ℝ) × ℝ)} {c c' : Colouring N F}
    (h : ∀ t, c.pigments t = c'.pigments t) : c = c' :=
  Subtype.ext (funext fun f => by
    obtain ⟨t, rfl⟩ := Quot.exists_rep f
    exact h t)

section Extend

variable {γ : Fin Γ.numEdges → Finset (Fin N)} {γ' : Fin Γ'.numEdges → Finset (Fin N)}
  {δ : Fin Δ.numEdges → Finset (Fin N)} {δ' : Fin Δ'.numEdges → Finset (Fin N)}
  {y : Colouring N W.toFoam} {P : Fin V.numTriangles → Finset (Fin N)}

/-- The pigments that twins and walls give agree along an edge of the piece. -/
theorem eq_of_corresponds (L : LooksAlike U W V) (hδ : Δ.IsColouring δ)
    (hcol : SameInnerColours U γ δ) (hy : W.bottomPigments y = γ)
    (hPl : ∀ s s', IsLocal U W s.1 → IsTwin W V s s' → P s'.1 = y.pigments s.1)
    (hPw : ∀ t e, IsOver U V t e → P t = δ e)
    {s : W.toFoam.Side} {s' : V.toFoam.Side} (hs : IsLocal U W s.1) (hs' : IsTwin W V s s')
    {x : W.toFoam.Side} {x' : V.toFoam.Side} (hx : edge W.vertex x = edge W.vertex s)
    (hx' : edge V.vertex x' = edge V.vertex s') (hc : Corresponds U W V x x') :
    P x'.1 = y.pigments x.1 := by
  classical
  rcases hc with ⟨hl, ht⟩ | ⟨hl, hl'⟩
  · exact hPl x x' hl ht
  obtain ⟨p, hpU, ha, hb, f', hf'⟩ := L.isEnd_of_mixed' y (hs'.isLocal_iff.2 hs) hl' hx'
  obtain ⟨f, hf, hft, hfh, -⟩ := L.symm.exists_innerAt (f := f') (p := p) (by simp [hf'])
  have hends : ∀ {A : PlaneWeb} {g : Fin A.numEdges}, g ∈ innerAt U A p →
      p ∈ segment ℝ (A.tail g) (A.head g) := fun hg => by
    rcases PlaneWeb.mem_segmentsThrough.1 (Finset.mem_filter.1 hg).1 with h | h <;> rw [← h]
    exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
  have hxp : (tail W.vertex x).1 = p := by
    have e : edge W.vertex x = edge V.vertex x' :=
      hx.trans (hs'.edge_eq.symm.trans hx'.symm)
    rcases Sym2.eq_iff.1 e with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [show tail W.vertex x = _ from h]
    exacts [ha, hb]
  obtain ⟨e, ho, hpe⟩ := exists_isOver_segment L.walls L.strict (exists_of_not_isLocal hl)
    (subset_convexHull ℝ _ (mem_range_self x.2))
  obtain ⟨e', ho', hpe'⟩ := exists_isOver_segment L.walls' L.strict (exists_of_not_isLocal hl')
    (subset_convexHull ℝ _ (mem_range_self x'.2))
  rw [show (W.vertex x.1 x.2).1 = p from hxp] at hpe
  rw [show (V.vertex x'.1 x'.2).1 = p from ha] at hpe'
  have hγ : Γ.IsColouring γ := hy ▸ isColouring_bottomPigments W y
  rw [hPw _ _ ho', pigments_of_isOver L.walls y ho, hy,
    colour_eq_through L.arcs' hδ hpU (L.arcs'.notMem_interior (ho'.outer L.walls') hpe') hpe'
      (hends (by simp [hf'] : f' ∈ innerAt U Δ p)),
    colour_eq_through L.arcs hγ hpU (L.arcs.notMem_interior (ho.outer L.walls) hpe) hpe (hends hf)]
  exact (hcol f f' (Finset.mem_filter.1 hf).2.1 (Finset.mem_filter.1 hf).2.2 hft.symm
    hfh.symm).symm

/-- The sides along an edge of the piece are equally many in the two foams. -/
theorem card_sidesAlong_eq (L : LooksAlike U W V) (y : Colouring N W.toFoam) {s : W.toFoam.Side}
    {s' : V.toFoam.Side} (hs : IsLocal U W s.1) (hs' : IsTwin W V s s') :
    (sidesAlong W.vertex s).card = (sidesAlong V.vertex s').card := by
  classical
  obtain ⟨hfwd, hback, hone⟩ := L.exists_corresponds y hs hs'
  choose f hf hfc using fun x : sidesAlong W.vertex s => hfwd x.1 (Foam.mem_sidesAlong.1 x.2)
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  refine Fintype.card_of_bijective (f := fun x => ⟨f x, Foam.mem_sidesAlong.2 (hf x)⟩)
    ⟨fun x x₁ h => Subtype.ext ?_, fun x' => ?_⟩
  · exact (hone x.1 x₁.1 (f x) (f x₁) (Foam.mem_sidesAlong.1 x.2) (Foam.mem_sidesAlong.1 x₁.2)
      (hf x) (hf x₁) (hfc x) (hfc x₁)).1.2 (congrArg Subtype.val h)
  · obtain ⟨x, hx, hxc⟩ := hback x'.1 (Foam.mem_sidesAlong.1 x'.2)
    refine ⟨⟨x, Foam.mem_sidesAlong.2 hx⟩, Subtype.ext ?_⟩
    exact (hone x x (f ⟨x, Foam.mem_sidesAlong.2 hx⟩) x'.1 hx hx (hf _)
      (Foam.mem_sidesAlong.1 x'.2) (hfc ⟨x, Foam.mem_sidesAlong.2 hx⟩) hxc).1.1 rfl

/-- The pigments are the same across a regular edge. -/
theorem eq_of_regularAdj (L : LooksAlike U W V) (hδ : Δ.IsColouring δ)
    (hcol : SameInnerColours U γ δ) (hy : W.bottomPigments y = γ)
    (hPl : ∀ s s', IsLocal U W s.1 → IsTwin W V s s' → P s'.1 = y.pigments s.1)
    (hPw : ∀ t e, IsOver U V t e → P t = δ e)
    {t t' : Fin V.numTriangles} (h : RegularAdj V.vertex t t') : P t = P t' := by
  classical
  obtain ⟨hne, k, k', he, hreg⟩ := h
  have local_case : ∀ z z' : V.toFoam.Side, IsLocal U V z.1 → edge V.vertex z' = edge V.vertex z →
      Triangulation.IsRegular V.vertex z → P z'.1 = P z.1 := by
    intro z z' hz he' hr
    obtain ⟨s, hs, -⟩ := L.symm.exists_twin hz
    have hsl : IsLocal U W s.1 := hs.isLocal_iff.2 hz
    obtain ⟨x, hx, hxc⟩ := (L.exists_corresponds y hsl hs.symm).2.1 z' he'
    rw [eq_of_corresponds L hδ hcol hy hPl hPw hsl hs.symm hx he' hxc, hPl s z hsl hs.symm]
    refine y.pigments_eq_of_regular ?_ hx
    change (sidesAlong W.vertex s).card = 2
    rw [card_sidesAlong_eq L y hsl hs.symm]
    exact hr
  by_cases ht : IsLocal U V t
  · exact (local_case (t, k) (t', k') ht he.symm hreg).symm
  by_cases ht' : IsLocal U V t'
  · refine local_case (t', k') (t, k) ht' he ?_
    change (sidesAlong V.vertex (t', k')).card = 2
    rw [Foam.sidesAlong_congr (F := V.toFoam) (s := (t, k)) (s' := (t', k')) he.symm]
    exact hreg
  rcases eq_or_upright L.walls' L.strict L.arcs' hδ hPw (z := (t, k)) (z' := (t', k')) ht ht'
    he.symm with h | ⟨p, hpU, ha, hb, hc⟩
  · exact h.symm
  -- over a vertex three triangles of the walls meet
  exfalso
  obtain ⟨a, b, c, ham, hbm, hcm, hab, hac, hbc, -, -⟩ := colouring_split hδ hc
  have side : ∀ g ∈ Δ.segmentsThrough p, ∃ z : V.toFoam.Side,
      edge V.vertex z = edge V.vertex (t, k) ∧ P z.1 = δ g := by
    intro g hg
    have hend := PlaneWeb.mem_segmentsThrough.1 hg
    have hpg : p ∈ segment ℝ (Δ.tail g) (Δ.head g) := by
      rcases hend with h | h <;> rw [← h]
      exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
    obtain ⟨u, hu, hui, huj, -⟩ := exists_wall_upright L.walls' L.strict L.arcs'
      (hend.imp (fun h => h ▸ hpU) fun h => h ▸ hpU) hpg hpg (t₀ := t) (i := k) (j := k + 1)
      (by omega) ha hb
    obtain ⟨l, hl⟩ := exists_side_of_mem (x := (t, k)) hui huj
    exact ⟨(u, l), hl, hPw u g hu⟩
  obtain ⟨za, hza, hPa⟩ := side a ham
  obtain ⟨zb, hzb, hPb⟩ := side b hbm
  obtain ⟨zc, hzc, hPc⟩ := side c hcm
  have h3 : 3 ≤ (sidesAlong V.vertex (t, k)).card := by
    refine (Finset.card_eq_three.2 ⟨za, zb, zc, ?_, ?_, ?_, rfl⟩).ge.trans
      (Finset.card_le_card fun w hw => Foam.mem_sidesAlong.2 ?_)
    · exact fun h => hab (hPa.symm.trans ((congrArg (fun z => P z.1) h).trans hPb))
    · exact fun h => hac (hPa.symm.trans ((congrArg (fun z => P z.1) h).trans hPc))
    · exact fun h => hbc (hPb.symm.trans ((congrArg (fun z => P z.1) h).trans hPc))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      exacts [hza, hzb, hzc]
  unfold Triangulation.IsRegular at hreg
  omega

/-- The pigments are shared out at a binding. -/
theorem union_of_thick (L : LooksAlike U W V) (hδ : Δ.IsColouring δ)
    (hcol : SameInnerColours U γ δ) (hy : W.bottomPigments y = γ)
    (hPl : ∀ s s', IsLocal U W s.1 → IsTwin W V s s' → P s'.1 = y.pigments s.1)
    (hPw : ∀ t e, IsOver U V t e → P t = δ e)
    (hcard : ∀ t, (P t).card = V.thickness (V.toFoam.facet t)) {d : V.toFoam.Side}
    (hd : IsThick V.vertex V.prev d) :
    P (V.prev d).1 ∪ P (V.prev (V.prev d)).1 = P d.1 := by
  classical
  set a := V.prev d
  set b := V.prev (V.prev d)
  obtain ⟨had, hbd, hba, hall⟩ := Foam.sidesAlong_of_binding (F := V.toFoam) hd.1
  have ea : edge V.vertex a = edge V.vertex d := Foam.edge_prev hd.1
  have eb : edge V.vertex b = edge V.vertex d :=
    (Foam.edge_prev (Foam.isBinding_prev hd.1)).trans ea
  have hflow : V.thickness (V.toFoam.facet a.1) + V.thickness (V.toFoam.facet b.1) =
      V.thickness (V.toFoam.facet d.1) := (V.toFoam.flow d hd).symm
  by_cases hloc : ∃ z, edge V.vertex z = edge V.vertex d ∧ IsLocal U V z.1
  · obtain ⟨z, hz, hzl⟩ := hloc
    obtain ⟨s, hs, -⟩ := L.symm.exists_twin hzl
    have hsl : IsLocal U W s.1 := hs.isLocal_iff.2 hzl
    obtain ⟨-, hback, hone⟩ := L.exists_corresponds y hsl hs.symm
    obtain ⟨xd, hxd, cd⟩ := hback d hz.symm
    obtain ⟨xa, hxa, ca⟩ := hback a (ea.trans hz.symm)
    obtain ⟨xb, hxb, cb⟩ := hback b (eb.trans hz.symm)
    have key : ∀ {x x'}, edge W.vertex x = edge W.vertex s → edge V.vertex x' = edge V.vertex d →
        Corresponds U W V x x' → P x'.1 = y.pigments x.1 ∧
          V.thickness (V.toFoam.facet x'.1) = W.thickness (W.toFoam.facet x.1) :=
      fun {x x'} hx hx' hc => ⟨eq_of_corresponds L hδ hcol hy hPl hPw hsl hs.symm hx
        (hx'.trans hz.symm) hc, (hone x x x' x' hx hx (hx'.trans hz.symm) (hx'.trans hz.symm)
          hc hc).2⟩
    obtain ⟨hd₁, hd₂⟩ := key hxd rfl cd
    obtain ⟨ha₁, ha₂⟩ := key hxa ea ca
    obtain ⟨hb₁, hb₂⟩ := key hxb eb cb
    have h₁ := hone _ _ _ _ hxd hxa hz.symm (ea.trans hz.symm) cd ca
    have h₂ := hone _ _ _ _ hxd hxb hz.symm (eb.trans hz.symm) cd cb
    have h₃ := hone _ _ _ _ hxa hxb (ea.trans hz.symm) (eb.trans hz.symm) ca cb
    have hbW : IsBinding W.vertex xd := by
      change (sidesAlong W.vertex xd).card = 3
      rw [Foam.sidesAlong_congr (F := W.toFoam) hxd, card_sidesAlong_eq L y hsl hs.symm,
        Foam.sidesAlong_congr (F := V.toFoam) hz]
      exact hd.1
    obtain ⟨dW, ⟨hdW, hde⟩, -⟩ := Foam.existsUnique_thick hbW
    obtain ⟨rfl, hpq⟩ := eq_thick_of_sum hdW hde.symm (hxa.trans (hxd.symm.trans hde.symm))
      (hxb.trans (hxd.symm.trans hde.symm)) (fun h => had (h₁.1.1 h).symm)
      (fun h => hbd (h₂.1.1 h).symm) (fun h => hba (h₃.1.1 h).symm)
      (show W.thickness _ = W.thickness _ + W.thickness _ by omega)
    have law : y.pigments (W.prev xd).1 ∪ y.pigments (W.prev (W.prev xd)).1 = y.pigments xd.1 :=
      y.2.2 xd hdW
    rw [hd₁, ha₁, hb₁, ← law]
    rcases hpq with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
    · rw [e₁, e₂]
    · rw [e₁, e₂, Finset.union_comm]
  push Not at hloc
  -- all three are walls
  have pos := fun z : V.toFoam.Side => V.toFoam.thickness_pos (V.toFoam.facet z.1)
  rcases eq_or_upright L.walls' L.strict L.arcs' hδ hPw (hloc d rfl) (hloc a ea) ea with
    hPa | ⟨p, hpU, hp₁, hp₂, hc⟩
  · exfalso
    have := congrArg Finset.card hPa
    rw [hcard, hcard] at this
    have := pos b
    omega
  obtain ⟨g, g₁, g₂, hgm, hg₁m, hg₂m, hgg₁, hgg₂, hg₁g₂, hun, hth⟩ := colouring_split hδ hc
  have side : ∀ e ∈ Δ.segmentsThrough p, ∃ z : V.toFoam.Side,
      edge V.vertex z = edge V.vertex d ∧ P z.1 = δ e := by
    intro e he
    have hend := PlaneWeb.mem_segmentsThrough.1 he
    have hpe : p ∈ segment ℝ (Δ.tail e) (Δ.head e) := by
      rcases hend with h | h <;> rw [← h]
      exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
    obtain ⟨u, hu, hui, huj, -⟩ := exists_wall_upright L.walls' L.strict L.arcs'
      (hend.imp (fun h => h ▸ hpU) fun h => h ▸ hpU) hpe hpe (t₀ := d.1) (i := d.2) (j := d.2 + 1)
      (by omega) hp₁ hp₂
    obtain ⟨l, hl⟩ := exists_side_of_mem (x := d) hui huj
    exact ⟨(u, l), hl, hPw u e hu⟩
  obtain ⟨z, hz, hPz⟩ := side g hgm
  obtain ⟨z₁, hz₁, hPz₁⟩ := side g₁ hg₁m
  obtain ⟨z₂, hz₂, hPz₂⟩ := side g₂ hg₂m
  obtain ⟨rfl, hpq⟩ := eq_thick_of_sum (F := V.toFoam) hd hz hz₁ hz₂
    (fun h => hgg₁ (hPz.symm.trans ((congrArg (fun x => P x.1) h).trans hPz₁)))
    (fun h => hgg₂ (hPz.symm.trans ((congrArg (fun x => P x.1) h).trans hPz₂)))
    (fun h => hg₁g₂ (hPz₁.symm.trans ((congrArg (fun x => P x.1) h).trans hPz₂)))
    (by rw [← hcard, ← hcard, ← hcard, hPz, hPz₁, hPz₂, hδ.1, hδ.1, hδ.1, hth])
  rw [hPz, ← hun, ← hPz₁, ← hPz₂]
  rcases hpq with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
  · rw [e₁, e₂]
  · rw [e₁, e₂, Finset.union_comm]

end Extend

/-- **A colouring is carried to the other realisation** by its pigments on twins and a colouring
of the other bottom web with the same pigments inside. -/
theorem exists_twinColouring_of_bottom (L : LooksAlike U W V)
    {δ : Fin Δ.numEdges → Finset (Fin N)} (hδ : Δ.IsColouring δ) (y : Colouring N W.toFoam)
    (hcol : SameInnerColours U (W.bottomPigments y) δ) :
    ∃ y' : Colouring N V.toFoam, IsTwinColouring U y y' ∧ V.bottomPigments y' = δ := by
  classical
  -- pigments of the triangles
  have hex : ∀ t', ∃ S : Finset (Fin N), (∀ s s', IsLocal U W s.1 → IsTwin W V s s' → s'.1 = t' →
      S = y.pigments s.1) ∧ ∀ e, IsOver U V t' e → S = δ e := by
    intro t'
    by_cases ht : IsLocal U V t'
    · obtain ⟨x, hx, -⟩ := L.symm.exists_twin (s := (t', 0)) ht
      refine ⟨y.pigments x.1, fun s s' _ hss' he => ?_, fun e he => absurd ht
        (he.not_isLocal L.walls')⟩
      obtain ⟨r, hr⟩ := exists_rotate_of_isTwin hss'
      have := isTwin_of_rotate hr (-r)
      rw [neg_add_cancel, he] at this
      exact congrArg (fun z => y.pigments z.1) (hx.unique this.symm)
    · obtain ⟨e, he⟩ := exists_isOver L.walls' L.strict (exists_of_not_isLocal ht)
      exact ⟨δ e, fun s s' hs hss' e' => absurd (e' ▸ hss'.isLocal_iff.2 hs) ht, fun e' he' =>
        colouring_eq_of_isOver L.walls' L.strict L.arcs' hδ he he'⟩
  choose P hPl' hPw using hex
  have hPl : ∀ s s', IsLocal U W s.1 → IsTwin W V s s' → P s'.1 = y.pigments s.1 :=
    fun s s' h h' => hPl' s'.1 s s' h h' rfl
  have hcard : ∀ t, (P t).card = V.thickness (V.toFoam.facet t) := fun t => by
    by_cases ht : IsLocal U V t
    · obtain ⟨x, hx, hxth⟩ := L.symm.exists_twin (s := (t, 0)) ht
      rw [hPl x (t, 0) (hx.isLocal_iff.2 ht) hx.symm]
      exact (y.2.1 _).trans hxth
    · obtain ⟨e, he⟩ := exists_isOver L.walls' L.strict (exists_of_not_isLocal ht)
      rw [hPw t e he, thickness_of_isOver L.walls' he]
      exact hδ.1 e
  let c : Facet V.vertex → Finset (Fin N) :=
    Quot.lift P fun _ _ h => eq_of_regularAdj L hδ hcol rfl hPl hPw h
  let y' : Colouring N V.toFoam := ⟨c, fun f => by
      obtain ⟨t, rfl⟩ := Quot.exists_rep f
      exact hcard t,
    fun d hd => union_of_thick L hδ hcol rfl hPl hPw hcard hd⟩
  have hy' : ∀ t, y'.pigments t = P t := fun _ => rfl
  -- a side of the piece on an end of the foam
  have inner : ∀ {z : V.toFoam.Side}, (tail V.vertex z).1 ∈ U → (head V.vertex z).1 ∈ U →
      (head V.vertex z).1 ≠ (tail V.vertex z).1 → IsLocal U V z.1 := fun {z} h₁ h₂ h =>
    by_contra fun hl => h (wall_upright L.walls' L.strict hl h₁ h₂).1
  have hbot : V.bottomPigments y' = δ := funext fun e => by
    change y'.pigments (V.bottomSide e).1 = δ e
    obtain ⟨et, eh, -⟩ := V.bottomSide_spec e
    by_cases he : Δ.tail e ∈ U ∧ Δ.head e ∈ U
    · obtain ⟨s, hs, -⟩ := L.symm.exists_twin (s := V.bottomSide e) (inner (by rw [et]; exact he.2)
        (by rw [eh]; exact he.1) (by rw [et, eh]; exact Δ.tail_ne_head e))
      obtain ⟨e₁, rfl⟩ := (exists_bottomSide W).choose_spec.2.1 s
        (by rw [hs.1, et]) (by rw [hs.2.1, eh])
      change IsTwin V W (V.bottomSide e) (W.bottomSide e₁) at hs
      obtain ⟨e₁t, e₁h, -⟩ := W.bottomSide_spec e₁
      have h₁ : Γ.head e₁ = Δ.head e := congrArg Prod.fst ((e₁t.symm.trans hs.1).trans et)
      have h₂ : Γ.tail e₁ = Δ.tail e := congrArg Prod.fst ((e₁h.symm.trans hs.2.1).trans eh)
      rw [hy', hPl _ _ (hs.isLocal_iff.2 (inner (by rw [et]; exact he.2) (by rw [eh]; exact he.1)
        (by rw [et, eh]; exact Δ.tail_ne_head e))) hs.symm]
      exact hcol e₁ e (h₂ ▸ he.1) (h₁ ▸ he.2) h₂.symm h₁.symm
    · obtain ⟨t, ht, -⟩ := exists_isOver_mem L.walls' L.strict L.arcs'
        (show Δ.tail e ∉ U ∨ Δ.head e ∉ U by tauto) (x := (Δ.tail e, 1 / 2))
        (left_mem_segment ℝ _ _) (by norm_num)
      exact (congrArg c (ht.facet_bottom L.walls').symm).trans (hPw t e ht)
  exact ⟨y', fun t t' ht ⟨r, hr⟩ => hPl (t, 0) (t', 0 + r) ht (isTwin_of_rotate hr 0), hbot⟩

/-- Twins of one colouring with the same pigments on the bottom are one. -/
theorem eq_of_isTwinColouring (L : LooksAlike U W V) {y : Colouring N W.toFoam}
    {z z' : Colouring N V.toFoam} (h : IsTwinColouring U y z) (h' : IsTwinColouring U y z')
    (hb : V.bottomPigments z = V.bottomPigments z') : z = z' := colouring_ext fun t => by
  by_cases ht : IsLocal U V t
  · obtain ⟨x, hx, -⟩ := L.symm.exists_twin (s := (t, 0)) ht
    have hr := exists_rotate_of_isTwin hx.symm
    rw [h x.1 t (hx.isLocal_iff.2 ht) hr, h' x.1 t (hx.isLocal_iff.2 ht) hr]
  · obtain ⟨e, he⟩ := exists_isOver L.walls' L.strict (exists_of_not_isLocal ht)
    rw [pigments_of_isOver L.walls' z he, pigments_of_isOver L.walls' z' he, hb]

/-- Twin colourings have the same pigments inside above. -/
theorem sameInnerColours_top (L : LooksAlike U W V) {y : Colouring N W.toFoam}
    {y' : Colouring N V.toFoam} (h : IsTwinColouring U y y') :
    SameInnerColours U (W.topPigments y) (V.topPigments y') := by
  intro e₀ e h₁ h₂ ht hh
  obtain ⟨et, eh, -⟩ := V.topSide_spec e
  have hne : (head V.vertex (V.topSide e)).1 ≠ (tail V.vertex (V.topSide e)).1 := by
    rw [et, eh]; exact (Δ'.tail_ne_head e).symm
  have hl : IsLocal U V (V.topSide e).1 := by_contra fun hl => hne
    (wall_upright L.walls' L.strict hl (by rw [et]; exact ht.symm ▸ h₁)
      (by rw [eh]; exact hh.symm ▸ h₂)).1
  obtain ⟨s, hs, -⟩ := L.symm.exists_twin (s := V.topSide e) hl
  obtain ⟨e₁, rfl⟩ := W.exists_topSide.choose_spec.2.1 s
    (by rw [hs.1, et]) (by rw [hs.2.1, eh])
  change IsTwin V W (V.topSide e) (W.topSide e₁) at hs
  obtain ⟨e₁t, e₁h, -⟩ := W.topSide_spec e₁
  have q₁ : Γ'.tail e₁ = Δ'.tail e := congrArg Prod.fst ((e₁t.symm.trans hs.1).trans et)
  have q₂ : Γ'.head e₁ = Δ'.head e := congrArg Prod.fst ((e₁h.symm.trans hs.2.1).trans eh)
  obtain rfl : e₀ = e₁ := Γ'.eq_of_ends (by rw [← ht, ← hh, q₁, q₂])
  exact (h _ _ (hs.isLocal_iff.2 hl) (exists_rotate_of_isTwin hs.symm)).symm

/-- **One colouring of the other realisation agrees on twins.** -/
theorem IsContext.existsUnique_twinColouring {γ : Fin Γ.numEdges → Finset (Fin N)}
    {γ' : Fin Γ'.numEdges → Finset (Fin N)} {δ : Fin Δ.numEdges → Finset (Fin N)}
    {δ' : Fin Δ'.numEdges → Finset (Fin N)} (C : IsContext U γ γ' δ δ') {T : LocalTerm N}
    (hW : T.IsRealizedBy U W) (hV : T.IsRealizedBy U V) {y : Colouring N W.toFoam}
    (hyb : W.bottomPigments y = γ) (hyt : W.topPigments y = γ') :
    ∃! y' : Colouring N V.toFoam, IsTwinColouring U y y' ∧ V.bottomPigments y' = δ ∧
      V.topPigments y' = δ' := by
  have L := C.looksAlike hW hV
  obtain ⟨y', htw, hbot⟩ :=
    exists_twinColouring_of_bottom L C.fillable'.isColouring y (hyb ▸ C.colours)
  have htop : V.topPigments y' = δ' := funext fun e => by
    by_cases he : Δ'.tail e ∈ U ∧ Δ'.head e ∈ U
    · obtain ⟨e₁, h₁, h₂, heq⟩ := C.innerTop.symm.subset
        (⟨e, he.1, he.2, rfl⟩ : (Δ'.tail e, Δ'.head e, Δ'.thickness e) ∈ innerSegments U Δ')
      simp only [Prod.mk.injEq] at heq
      exact ((sameInnerColours_top L htw e₁ e h₁ h₂ heq.1 heq.2.1).symm.trans
        (congrFun hyt e₁)).trans (C.coloursTop e₁ e h₁ h₂ heq.1 heq.2.1)
    · have hout : Δ'.tail e ∉ U ∨ Δ'.head e ∉ U := by tauto
      have hmem : (Δ'.tail e, Δ'.head e) ∈ outerSegments U Δ := by
        rw [C.outer']; exact ⟨e, hout, rfl⟩
      obtain ⟨e₀, h₀, heq⟩ := hmem
      obtain ⟨e₀t, e₀h⟩ := Prod.mk.inj heq
      rw [← RootValue.bottomPigments_eq_topPigments C.strict C.closed hV y' e₀t e₀h h₀, hbot]
      exact C.coloursOuter' e₀ e h₀ e₀t e₀h
  exact ⟨y', ⟨htw, hbot, htop⟩,
    fun z ⟨hz, hzb, _⟩ => eq_of_isTwinColouring L hz htw (hzb.trans hbot.symm)⟩

/-- **Twins have one numerator:** all dots are over the disc. -/
theorem numerator_eq_of_isTwinColouring {T : LocalTerm N} (hW : T.IsRealizedBy U W)
    (hV : T.IsRealizedBy U V) {y : Colouring N W.toFoam} {y' : Colouring N V.toFoam}
    (h : IsTwinColouring U y y') : V.numerator y' = W.numerator y := by
  classical
  have hex : ∀ t, IsLocal U W t → ∃ t', (∃ r, ∀ k, V.vertex t' (k + r) = W.vertex t k) ∧
      convexHull ℝ (range (W.vertex t)) ⊆ convexHull ℝ (range (V.vertex t')) := fun t ht => by
    obtain ⟨t', r, -, hr, -⟩ := TangleMaps.exists_twin_triangle hW hV ht
    exact ⟨t', ⟨r, hr⟩, convexHull_mono (range_subset_iff.2 fun i => ⟨i + r, hr i⟩)⟩
  obtain ⟨-, hwall, -, hdot, site, hsite, hdec⟩ := hW
  obtain ⟨-, -, -, -, site', hsite', hdec'⟩ := hV
  have hsites : ∀ j, y'.1 (site' j) = y.1 (site j) := fun j => by
    obtain ⟨hp, huniq⟩ := hsite j
    obtain ⟨t, ht⟩ := mem_iUnion.1 hp
    have hl : IsLocal U W t := by
      by_contra hl
      exact (hwall t (not_forall.1 hl) ht).1.2 (hdot _ (List.getElem_mem j.2))
    obtain ⟨t', hrot, hsub⟩ := hex t hl
    rw [← huniq t ht, ← (hsite' j).2 t' (hsub ht)]
    exact h t t' hl hrot
  let val : Finset (Fin N) → ℕ → MvPolynomial (Fin N) ℤ := fun S i =>
    MvPolynomial.rename (S.orderEmbOfFin rfl) (MvPolynomial.esymm (Fin S.card) ℤ i)
  have hval : ∀ {n : ℕ} (S : Finset (Fin N)) (hS : S.card = n) (i : ℕ),
      MvPolynomial.rename (S.orderEmbOfFin hS) (MvPolynomial.esymm (Fin n) ℤ i) = val S i := by
    intro n S hS i
    subst hS
    rfl
  have key : ∀ {A A' : PlaneWeb} (X : FoamBetween A A') (x : Colouring N X.toFoam)
      (st : Fin T.dots.length → Facet X.vertex),
      (∀ f, (X.decoration f : MvPolynomial (Fin (X.thickness f)) ℤ) =
        ∏ j ∈ Finset.univ.filter (fun j => st j = f),
          MvPolynomial.esymm (Fin (X.thickness f)) ℤ T.dots[j].2) →
      X.numerator x = ∏ j : Fin T.dots.length, val (x.1 (st j)) T.dots[j].2 := by
    intro A A' X x st hst
    have : Fintype (Facet X.vertex) := Fintype.ofFinite _
    rw [← Finset.prod_fiberwise Finset.univ st]
    refine Finset.prod_congr (Finset.ext fun f => by simp) fun f _ => ?_
    rw [hst f, map_prod]
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [(Finset.mem_filter.1 hj).2]
    exact hval _ _ _
  rw [key W y site hdec, key V y' site' hdec']
  exact Finset.prod_congr rfl fun j _ => by rw [hsites]

/-- The two contexts may be exchanged. -/
theorem IsContext.symm {γ : Fin Γ.numEdges → Finset (Fin N)}
    {γ' : Fin Γ'.numEdges → Finset (Fin N)} {δ : Fin Δ.numEdges → Finset (Fin N)}
    {δ' : Fin Δ'.numEdges → Finset (Fin N)} (C : IsContext U γ γ' δ δ') :
    IsContext U δ δ' γ γ' where
  strict := C.strict
  closed := C.closed
  arcs := C.arcs'
  arcsTop := C.arcsTop'
  arcs' := C.arcs
  arcsTop' := C.arcsTop
  inner := C.inner.symm
  innerTop := C.innerTop.symm
  outer := C.outer'
  outer' := C.outer
  fillable := C.fillable'
  fillableTop := C.fillableTop'
  fillable' := C.fillable
  fillableTop' := C.fillableTop
  colours e e' h h' ht hh := (C.colours e' e (ht ▸ h) (hh ▸ h') ht.symm hh.symm).symm
  coloursTop e e' h h' ht hh := (C.coloursTop e' e (ht ▸ h) (hh ▸ h') ht.symm hh.symm).symm
  coloursOuter := C.coloursOuter'
  coloursOuter' := C.coloursOuter

/-- **The colourings of the realisations correspond,** by the pigments on twins, with one
numerator. -/
theorem IsContext.exists_colouringEquiv {γ : Fin Γ.numEdges → Finset (Fin N)}
    {γ' : Fin Γ'.numEdges → Finset (Fin N)} {δ : Fin Δ.numEdges → Finset (Fin N)}
    {δ' : Fin Δ'.numEdges → Finset (Fin N)} (C : IsContext U γ γ' δ δ') {T : LocalTerm N}
    {W : FoamBetween Γ Γ'} {V : FoamBetween Δ Δ'} (hW : T.IsRealizedBy U W)
    (hV : T.IsRealizedBy U V) :
    ∃ Ψ : {y : Colouring N W.toFoam // W.bottomPigments y = γ ∧ W.topPigments y = γ'} ≃
        {y' : Colouring N V.toFoam // V.bottomPigments y' = δ ∧ V.topPigments y' = δ'},
      ∀ y, IsTwinColouring U y.1 (Ψ y).1 ∧ V.numerator (Ψ y).1 = W.numerator y.1 := by
  choose f hf hfu using fun y : {y : Colouring N W.toFoam //
      W.bottomPigments y = γ ∧ W.topPigments y = γ'} =>
    C.existsUnique_twinColouring hW hV y.2.1 y.2.2
  choose g hg hgu using fun y : {y : Colouring N V.toFoam //
      V.bottomPigments y = δ ∧ V.topPigments y = δ'} =>
    C.symm.existsUnique_twinColouring hV hW y.2.1 y.2.2
  refine ⟨⟨fun y => ⟨f y, (hf y).2⟩, fun y => ⟨g y, (hg y).2⟩,
    fun y => Subtype.ext (hgu _ y.1 ⟨(hf y).1.symm, y.2⟩).symm,
    fun y => Subtype.ext (hfu _ y.1 ⟨(hg y).1.symm, y.2⟩).symm⟩,
    fun y => ⟨(hf y).1, numerator_eq_of_isTwinColouring hW hV (hf y).1⟩⟩

end FloerLinks.Locality

end
