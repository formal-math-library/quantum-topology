import Canon.Bridge.Proofs.Knot.Movie.Isotopy
import Canon.Bridge.Proofs.Knot.Movie.PlanarStretch
import Canon.Lemmas.Diagram.PresentsCurls
import Canon.Lemmas.Links3.Proofs.Knot.DoublePointPaths
import Canon.Lemmas.Links3.Proofs.Knot.LocalIsotopyPiece
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.EventColumn
import Canon.Other.Proofs.Lemmas.Knot.LinkingIsotopy

/-!
# Isotopies of the plane in the movie of a link cobordism

Two descriptions of the pieces of a movie in which the link diagram only moves by an isotopy of the
plane agree.  The proofs take the cobordism to be a surface in the slab `ℝ³ × [0, 1]`
(`Knot.LinkCobordism.toSlab`), follow the crossings of drawings of its slices, and name what becomes
of the crossings and circles by a relabelling of codes.  The official piece follows the darts of the
codes along an isotopy of the slices.

## Main results

* `Published3.Links.PlanarIsotopyPiece.darts`: the bijection of the darts that belongs to a
  relabelling.
* `Published3.Links.PlanarIsotopyPiece.isPlanarIsotopyPiece_iff`
-/

noncomputable section

open Knot Real Set
open Canon (CircleReparam)
open scoped Manifold

namespace Published3.Links.PlanarIsotopyPiece

variable {n₀ n₁ n : ℕ} {L₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁} {S : Knot.LinkCobordism L₀ L₁} {a b : ℝ}
  {Φ : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- The components of the last link of an isotopy may be run through at other paces. -/
theorem exists_repaced (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (h : LinkCobordism.IsIsotopyPiece S a b Φ) (g : Fin n → CircleReparam) :
    ∃ Ψ, LinkCobordism.IsIsotopyPiece S a b Ψ ∧ Ψ a = Φ a ∧
      ∀ i s, Ψ b i s = Φ b i (2 * π * (g i).toFun ((2 * π)⁻¹ * s)) := by
  let lam : ℝ → ℝ := fun t => (t - a) / (b - a)
  have hlam : Continuous lam := by fun_prop
  let Ψ : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n := fun t =>
    Link.ofPeriodOne ((Φ t).toPeriodOne.repace fun i => (g i).path (lam t)) (Equiv.refl _)
  have hΨ (t : ℝ) (i : Fin n) (s : ℝ) :
      Ψ t i s = Φ t i (2 * π * ((g i).path (lam t)).toFun ((2 * π)⁻¹ * s)) := rfl
  have hder (t : ℝ) (i : Fin n) (s : ℝ) :
      deriv (Ψ t i) s = deriv ((g i).path (lam t)).toFun ((2 * π)⁻¹ * s) •
        deriv (Φ t i) (2 * π * ((g i).path (lam t)).toFun ((2 * π)⁻¹ * s)) := by
    have h1 : HasDerivAt (fun s => 2 * π * ((g i).path (lam t)).toFun ((2 * π)⁻¹ * s))
        (deriv ((g i).path (lam t)).toFun ((2 * π)⁻¹ * s)) s := by
      have := ((((g i).path (lam t)).differentiable ((2 * π)⁻¹ * s)).hasDerivAt.comp s
        ((hasDerivAt_id s).const_mul (2 * π)⁻¹)).const_mul (2 * π)
      refine this.congr_deriv ?_
      field_simp
    exact ((((Φ t).contDiff i).differentiable (by simp) _).hasDerivAt.scomp s h1).deriv
  have hpath (i : Fin n) : Continuous fun p : ℝ × ℝ => (lam p.1, (2 * π)⁻¹ * p.2) := by fun_prop
  refine ⟨Ψ, ⟨h.1, fun i => ?_, fun t ht => ?_⟩, Link.ext fun i s => ?_, fun i s => ?_⟩
  · have h1 : ContinuousOn (fun p : ℝ × ℝ =>
        (p.1, 2 * π * ((g i).path (lam p.1)).toFun ((2 * π)⁻¹ * p.2))) (Icc a b ×ˢ univ) :=
      (continuous_fst.prodMk (continuous_const.mul
        ((g i).contDiff_path.continuous.comp (hpath i)))).continuousOn
    have h2 := (h.2.1 i).comp h1 fun p hp => ⟨hp.1, mem_univ _⟩
    have h3 : ContinuousOn (fun p : ℝ × ℝ =>
        deriv ((g i).path (lam p.1)).toFun ((2 * π)⁻¹ * p.2)) (Icc a b ×ˢ univ) :=
      ((Canon.contDiff_deriv_snd (f := fun u t => ((g i).path u).toFun t)
        (g i).contDiff_path).continuous.comp (hpath i)).continuousOn
    exact h2.fst.prodMk ((h3.smul h2.snd).congr fun p _ => hder p.1 i p.2)
  · have ht01 := Icc_subset_Icc ha hb ht
    refine (isSliceAt_iff S ht01 _ _).2 (Canon.LinkCobordism.IsSliceAt.repace ?_ _)
    refine (isSliceAt_iff S ht01 _ (Equiv.refl _)).1 ?_
    rw [Link.ofPeriodOne_toPeriodOne]
    exact h.2.2 t ht
  · refine congrArg (Φ a i) ?_
    simp only [lam, CircleReparam.path, sub_self, zero_div, Real.smoothTransition.zero]
    field_simp
    ring
  · rw [hΨ]
    simp [lam, CircleReparam.path, div_self (sub_ne_zero.2 hab.ne')]

/-- The times from `a` to `b`, counted from `0` to `1`. -/
theorem mapsTo_time (hab : a ≤ b) : MapsTo (fun t => a + t * (b - a)) (Icc 0 1) (Icc a b) :=
  fun t ht => ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩

/-- If an interval is covered by finitely many disjoint closed sets, then all of it lies in one of
them. -/
theorem mem_of_closed_cover {ι : Type*} [Finite ι] {A : ι → Set ℝ} (hab : a ≤ b)
    (hA : ∀ c, IsClosed (A c)) (hcov : Icc a b ⊆ ⋃ c, A c)
    (hdis : ∀ c c' t, t ∈ A c → t ∈ A c' → c = c') {c₀ : ι} (h₀ : a ∈ A c₀) : b ∈ A c₀ := by
  have hcl : IsClosed (⋃ c : {c // c ≠ c₀}, A c) := isClosed_iUnion_of_finite fun c => hA c
  have hsub : Icc a b ⊆ A c₀ ∪ ⋃ c : {c // c ≠ c₀}, A c := fun t ht => by
    obtain ⟨c, hc⟩ := mem_iUnion.1 (hcov ht)
    by_cases h : c = c₀
    · exact .inl (h ▸ hc)
    · exact .inr (mem_iUnion.2 ⟨⟨c, h⟩, hc⟩)
  have hemp : Icc a b ∩ (A c₀ ∩ ⋃ c : {c // c ≠ c₀}, A c) = ∅ :=
    eq_empty_of_forall_notMem fun t ht => by
      obtain ⟨c, hc⟩ := mem_iUnion.1 ht.2.2
      exact c.2 (hdis _ _ _ hc ht.2.1)
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_Icc _ _ (hA c₀) hcl hsub hemp
    with h | h
  · exact h (right_mem_Icc.2 hab)
  · obtain ⟨c, hc⟩ := mem_iUnion.1 (h (left_mem_Icc.2 hab))
    exact absurd (hdis _ _ _ hc h₀) c.2

/-- A sweep and an isotopy of the slices lead from a component to the same component. -/
theorem eq_final {M M' : Canon.Link} (γ : S.toSlab.Sweep a b M M')
    (hΦ : LinkCobordism.IsIsotopyPiece S a b Φ) (hab : Icc a b ⊆ Icc 0 1) {i : Fin n}
    {k : Fin M.numComponents} {k' : Fin M'.numComponents} (h0 : Φ a i 0 ∈ range (M.curve k))
    (h1 : Φ b i 0 ∈ range (M'.curve k')) : k' = γ.final k := by
  have hred {L : Canon.Link} {j} {x} (h : x ∈ range (L.curve j)) :
      ∃ s ∈ Icc (0 : ℝ) 1, L.curve j s = x := by
    obtain ⟨s, rfl⟩ := h
    obtain ⟨r, hr, he⟩ := (L.periodic j).exists_mem_Ico₀ one_pos s
    exact ⟨r, Ico_subset_Icc_self hr, he.symm⟩
  have hcl (j : Fin M.numComponents) : IsClosed (Prod.fst '' (Icc a b ×ˢ Icc (0 : ℝ) 1 ∩
      {p | (γ.link p.1).curve (γ.component p.1 j) p.2 = Φ p.1 i 0})) := by
    have hc : ContinuousOn (fun p : ℝ × ℝ => ((γ.link p.1).curve (γ.component p.1 j) p.2,
        Φ p.1 i 0)) (Icc a b ×ˢ Icc 0 1) :=
      ((γ.continuousOn j).mono (prod_mono_right (subset_univ _))).prodMk
        ((hΦ.2.1 i).fst.comp (f := fun p : ℝ × ℝ => (p.1, 0)) (by fun_prop)
          fun p hp => ⟨hp.1, mem_univ _⟩)
    have hcpt := isCompact_Icc (a := a) (b := b) |>.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    exact ((hcpt.of_isClosed_subset
      (hc.preimage_isClosed_of_isClosed hcpt.isClosed isClosed_diagonal)
        inter_subset_left).image continuous_fst).isClosed
  have hcov (t) (ht : t ∈ Icc a b) : Φ t i 0 ∈ (γ.link t).image := by
    rw [← (γ.isSliceAt t ht).1]
    exact ⟨((hΦ.2.2 t ht).1 _).2 (Link.mem_carrier.2 ⟨i, 0, rfl⟩), hab ht⟩
  have hkey := mem_of_closed_cover hΦ.1 hcl (c₀ := k) (fun t ht => ?_) (fun j j' t h h' => ?_) ?_
  · obtain ⟨⟨b, s⟩, ⟨-, hs⟩, rfl⟩ := hkey
    obtain ⟨r, hr⟩ := h1
    obtain ⟨θ, hθ⟩ := γ.final_eq k
    exact (M'.eq_imp _ _ _ _ (hr.trans (hs.symm.trans (hθ s).symm))).1
  · obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov t ht)
    obtain ⟨s, hs, he⟩ := hred hj
    exact mem_iUnion.2 ⟨(γ.component t).symm j, (t, s), ⟨⟨ht, hs⟩, by simpa using he⟩, rfl⟩
  · obtain ⟨⟨t, s⟩, ⟨-, hs⟩, rfl⟩ := h
    obtain ⟨⟨t', s'⟩, ⟨-, hs'⟩, ht⟩ := h'
    obtain rfl : t' = t := ht
    exact (γ.component t').injective ((γ.link t').eq_imp _ _ _ _ (hs.trans hs'.symm)).1
  · obtain ⟨s, hs, he⟩ := hred h0
    exact ⟨(a, s), ⟨⟨left_mem_Icc.2 hΦ.1, hs⟩, (γ.start_eq k s).trans he⟩, rfl⟩

section Frames

variable {X Y : Σ P : Diagram.PD, P.Orientation} {F : Frame X} {G : Frame Y}
  {M : (X.1.toLinkDiagram X.2).Relabelling (Y.1.toLinkDiagram Y.2)}
  {Φ : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) F.n} {e : Fin F.n ≃ Fin G.n}

/-- The bijection of the darts that belongs to a relabelling of the translated codes. -/
def darts (M : (X.1.toLinkDiagram X.2).Relabelling (Y.1.toLinkDiagram Y.2)) : X.1.Dart ≃ Y.1.Dart :=
  (X.1.slotDart X.2).symm.trans
    ((M.crossing.prodCongr (Equiv.refl (Fin 4))).trans (Y.1.slotDart Y.2))

/-- A relabelling takes a dart to the dart at the same slot of the new crossing. -/
theorem darts_slotDart (x : Fin X.1.numCrossings × Fin 4) :
    darts M (X.1.slotDart X.2 x) = Y.1.slotDart Y.2 (Prod.map M.crossing id x) :=
  congrArg (fun x : Fin X.1.numCrossings × Fin 4 => Y.1.slotDart Y.2 (Prod.map M.crossing id x))
    ((X.1.slotDart X.2).symm_apply_apply x)

/-- A continuous function without zeros on an interval has one sign. -/
theorem pos_of_pos {H : ℝ → ℝ} (hH : ContinuousOn H (Icc a b)) (hne : ∀ t ∈ Icc a b, H t ≠ 0)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (h : 0 < H s) : 0 < H t := by
  by_contra h'
  obtain ⟨r, hr, h0⟩ := isPreconnected_Icc.intermediate_value ht hs hH ⟨not_lt.1 h', h.le⟩
  exact hne r hr h0

/-- A crossing of a frame is drawn below the point of the link at each of its darts. -/
theorem crossingPoint_eq (F : Frame X) (x : X.1.Dart) : F.toDrawing.crossingPoint x.1 =
    (F.link (F.comp x) (F.par x) 0, F.link (F.comp x) (F.par x) 1) := by
  rw [F.crossingPoint_toDrawing, Frame.dartPoint, F.isProjectionOf.1]
  rfl

/-- The dart to which an isotopy of the slices carries a dart is the one of the relabelling. -/
theorem eq_darts (ha : 0 ≤ a) (hb : b ≤ 1) (hΦ : LinkCobordism.IsIsotopyPiece S a b Φ)
    (h0 : Φ a = F.link) (h1 : ∀ i s, Φ b i s = G.link (e i) s)
    (hM : S.toSlab.IsPlanarIsotopyPiece a b F.toDrawing G.toDrawing M) {x : X.1.Dart}
    {y : Y.1.Dart} (hxy : CarriesDart F G (fun u => Φ (a + u * (b - a))) e x y) :
    y = darts M x := by
  obtain ⟨γ, W, hW, -⟩ := hM
  obtain ⟨hc1, hc2, hout, u, v, hu, hv, hu0, hv0, hu1, hv1, huv⟩ := hxy
  let τ : ℝ → ℝ := fun t => a + t * (b - a)
  have hτ : MapsTo τ (Icc 0 1) (Icc a b) := mapsTo_time hΦ.1
  have hτ0 : τ 0 = a := by simp [τ]
  have hτ1 : τ 1 = b := by simp [τ]
  have hτc : Continuous τ := by fun_prop
  have hpt (i : Fin F.n) (w : ℝ → ℝ) (hw : ContinuousOn w (Icc 0 1)) :
      ContinuousOn (fun t => Φ (τ t) i (w t)) (Icc 0 1) :=
    (hΦ.2.1 i).fst.comp (hτc.continuousOn.prodMk hw) fun t ht => ⟨hτ ht, mem_univ _⟩
  have hend {i : Fin F.n} {k : Fin G.n} {s r : ℝ} (hk : k = e i) (h : (s : Real.Angle) = r) :
      Φ b i s = G.link k r := by
    rw [h1, hk]
    exact G.link.apply_eq_of_angle_eq _ h
  let z : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => Φ (τ t) (F.comp x) (u t)
  let z' : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => Φ (τ t) (F.comp (X.1.rot x)) (v t)
  have hz : ContinuousOn z (Icc 0 1) := hpt _ u hu
  have hz' : ContinuousOn z' (Icc 0 1) := hpt _ v hv
  have hne (t) (ht : t ∈ Icc (0 : ℝ) 1) : z t ≠ z' t := fun he =>
    (huv t ht).2 ((Φ (τ t)).injective he)
  have hsh (t) (ht : t ∈ Icc (0 : ℝ) 1) : (z t 0, z t 1) = (z' t 0, z' t 1) :=
    vertProj_eq_iff.1 (huv t ht).1
  have himg (t) (ht : t ∈ Icc (0 : ℝ) 1) (i s) : Φ (τ t) i s ∈ (γ.link (τ t)).image := by
    rw [← (γ.isSliceAt _ (hτ ht)).1]
    exact ⟨((hΦ.2.2 _ (hτ ht)).1 _).2 (Link.mem_carrier.2 ⟨i, s, rfl⟩),
      Icc_subset_Icc ha hb (hτ ht)⟩
  have hz0 : z 0 = F.link (F.comp x) (F.par x) := by simp only [z, hτ0, hu0, h0]
  have hz1 : z 1 = G.link (G.comp y) (G.par y) := by simp only [z, hτ1]; exact hend hc1 hu1
  have hz'0 : z' 0 = F.link (F.comp (X.1.rot x)) (F.par (X.1.rot x)) := by
    simp only [z', hτ0, hv0, h0]
  have hz'1 : z' 1 = G.link (G.comp (Y.1.rot y)) (G.par (Y.1.rot y)) := by
    simp only [z', hτ1]; exact hend hc2 hv1
  have hz2 : ContinuousOn (fun t => ((z t 0, z t 1) : ℝ × ℝ)) (Icc 0 1) := by fun_prop
  have hcross : y.1 = M.crossing x.1 := by
    have hkey := mem_of_closed_cover (a := 0) (b := 1) zero_le_one (c₀ := x.1)
      (A := fun c => Icc 0 1 ∩ {t | (W (τ t)).crossingPoint c = (z t 0, z t 1)})
      (fun c => (((hW c).1.comp hτc.continuousOn hτ).prodMk hz2).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_diagonal)
      (fun t ht => mem_iUnion.2 (((W (τ t)).exists_crossingPoint_eq (himg t ht _ _) (himg t ht _ _)
        (hne t ht) (hsh t ht)).imp fun c hc => ⟨ht, hc⟩))
      (fun c c' t h h' => (W (τ t)).crossingPoint_injective (h.2.trans h'.2.symm))
      ⟨left_mem_Icc.2 zero_le_one, ?_⟩
    · refine G.toDrawing.crossingPoint_injective ((crossingPoint_eq G y).trans ?_)
      rw [← hz1]
      exact hkey.2.symm.trans ((congrArg (fun t => (W t).crossingPoint x.1) hτ1).trans (hW x.1).2.2)
    · refine (congrArg (fun t => (W t).crossingPoint x.1) hτ0).trans ((hW _).2.1.trans ?_)
      rw [hz0]
      exact crossingPoint_eq F x
  have hover : Y.1.isOver y = X.1.isOver x := by
    let H : ℝ → ℝ := fun t => z t 2 - z' t 2
    have hH : ContinuousOn H (Icc 0 1) := by fun_prop
    have hH0 (t) (ht : t ∈ Icc (0 : ℝ) 1) : H t ≠ 0 := fun he => hne t ht <|
      DoublePointPaths.eq_of_vertProj_eq (huv t ht).1 (sub_eq_zero.1 he)
    have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    have hF : 0 < H 0 ↔ X.1.isOver x = true := by
      rw [← F.height_dartParam_lt_iff x, sub_pos, hz0, hz'0]
      simp [Frame.dartParam, mul_div_cancel₀ _ (two_pi_pos.ne')]
    have hG : 0 < H 1 ↔ Y.1.isOver y = true := by
      rw [← G.height_dartParam_lt_iff y, sub_pos, hz1, hz'1]
      simp [Frame.dartParam, mul_div_cancel₀ _ (two_pi_pos.ne')]
    exact Bool.eq_iff_iff.2 (hG.symm.trans
      (.trans ⟨pos_of_pos hH hH0 h11 h01, pos_of_pos hH hH0 h01 h11⟩ hF))
  obtain ⟨x, rfl⟩ := (X.1.slotDart X.2).surjective x
  obtain ⟨y, rfl⟩ := (Y.1.slotDart Y.2).surjective y
  rw [darts_slotDart]
  replace hcross : y.1 = M.crossing x.1 := hcross
  have hslot : y.2 = x.2 := slot_eq_of_out_of_isOver (o := X.2) (o' := Y.2)
    (by rw [hcross]; exact M.isPositive_eq x.1) hout hover
  exact congrArg (Y.1.slotDart Y.2) (Prod.ext hcross hslot)

/-- If the crossings of the slices move continuously, then an isotopy of the slices carries every
dart. -/
theorem exists_carriesDart (hΦ : LinkCobordism.IsIsotopyPiece S a b Φ) (h0 : Φ a = F.link)
    (h1 : ∀ i s, Φ b i s = G.link (e i) s)
    (hD : ∀ t ∈ Icc a b, ∃ D : Diagram.PlaneDiagram F.n, D.IsProjectionOf (Φ t))
    (hM : S.toSlab.IsPlanarIsotopyPiece a b F.toDrawing G.toDrawing M) (x : X.1.Dart) :
    ∃ y, CarriesDart F G (fun u => Φ (a + u * (b - a))) e x y := by
  obtain ⟨γ, W, hW, -⟩ := hM
  let τ : ℝ → ℝ := fun t => a + t * (b - a)
  have hτ : MapsTo τ (Icc 0 1) (Icc a b) := mapsTo_time hΦ.1
  have hτ0 : τ 0 = a := by simp [τ]
  have hτ1 : τ 1 = b := by simp [τ]
  have hτc : Continuous τ := by fun_prop
  have hc (i) : ContinuousOn (fun p : ℝ × ℝ => (Φ (τ p.1) i p.2, deriv (Φ (τ p.1) i) p.2))
      (Icc 0 1 ×ˢ univ) :=
    (hΦ.2.1 i).comp (f := fun p : ℝ × ℝ => (τ p.1, p.2)) (by fun_prop)
      fun p hp => ⟨hτ hp.1, mem_univ _⟩
  let p : ℝ → EuclideanSpace ℝ (Fin 2) := fun t =>
    LocalIsotopyPiece.coords.symm ((W (τ t)).crossingPoint x.1)
  have hp : ContinuousOn p (Icc 0 1) := LocalIsotopyPiece.coords.symm.continuous.comp_continuousOn
    ((hW x.1).1.comp hτc.continuousOn hτ)
  have hstart (x' : X.1.Dart) (hx : x'.1 = x.1) :
      Diagram.vertProj (Φ (τ 0) (F.comp x') (F.par x')) = p 0 := by
    refine LocalIsotopyPiece.coords.injective ?_
    simp only [p, ContinuousLinearEquiv.apply_symm_apply]
    refine .trans ?_ (congrArg (fun t => (W t).crossingPoint x.1) hτ0).symm
    rw [(hW x.1).2.1, ← hx, hτ0, h0]
    exact (crossingPoint_eq F x').symm
  have hmem (t) (ht : t ∈ Icc (0 : ℝ) 1) : ∃ y ∈ (Φ (τ t)).carrier, ∃ z ∈ (Φ (τ t)).carrier,
      y ≠ z ∧ Diagram.vertProj y = p t ∧ Diagram.vertProj z = p t := by
    let q (k : Bool) := (W (τ t)).strand (x.1, k)
    have himg (k : Bool) : (γ.link (τ t)).curve (q k).1 (q k).2 ∈ (Φ (τ t)).carrier :=
      ((hΦ.2.2 _ (hτ ht)).1 _).1
        ((γ.isSliceAt _ (hτ ht)).1.symm.subset (mem_iUnion.2 ⟨(q k).1, (q k).2, rfl⟩)).1
    have hproj (k : Bool) : Diagram.vertProj ((γ.link (τ t)).curve (q k).1 (q k).2) = p t :=
      LocalIsotopyPiece.coords.injective (.trans ((W (τ t)).shadow_strand x.1 k)
        (LocalIsotopyPiece.coords.apply_symm_apply _).symm)
    exact ⟨_, himg true, _, himg false,
      fun he => ((W (τ t)).higher x.1).ne (congrArg (fun z => z 2) he).symm, hproj _, hproj _⟩
  obtain ⟨u, v, hu, hv, hu0, hv0, huv⟩ := DoublePointPaths.exists_paths hc
    (fun t ht => hD _ (hτ ht)) hp hmem (hstart x rfl) (hstart (X.1.rot x) rfl)
    (F.isMarking.not_sameParam_rot x)
  -- the parameters at the end are those of a dart and of the next one
  obtain ⟨heq, hne⟩ := huv 1 ⟨zero_le_one, le_rfl⟩
  replace heq : G.diagram (e (F.comp x)) (u 1) = G.diagram (e (F.comp (X.1.rot x))) (v 1) := by
    rw [G.isProjectionOf.1, G.isProjectionOf.1, ← h1, ← h1, ← hτ1]
    exact heq
  replace hne : ¬ Diagram.SameParam (e (F.comp x)) (e (F.comp (X.1.rot x))) (u 1) (v 1) :=
    fun hs => hne ⟨e.injective hs.1, hs.2⟩
  obtain ⟨y, hy, hout⟩ := G.isMarking.exists_dart (G.diagram.mem_crossings heq hne) (X.2.out x)
  have hrot : Diagram.SameParam (e (F.comp (X.1.rot x))) (G.comp (Y.1.rot y)) (v 1)
      (G.par (Y.1.rot y)) := by
    refine (G.diagram.sameParam_or_sameParam ((G.isMarking.apply_dart_eq y).trans
      (G.isMarking.apply_dart_eq (Y.1.rot y)).symm) ?_
        (G.isMarking.not_sameParam_rot y)).resolve_left fun hs => hne (hs.trans hy).symm
    rw [← heq]
    exact (G.diagram.apply_eq_of_sameParam hy).symm
  have hang {i j : Fin G.n} {s r : ℝ} (h : Diagram.SameParam i j s r) : (s : Real.Angle) = r :=
    Real.Angle.angle_eq_iff_two_pi_dvd_sub.2 ⟨h.2.choose, by linarith [h.2.choose_spec]⟩
  exact ⟨y, hy.1, hrot.1.symm, hout, u, v, hu.continuousOn, hv.continuousOn, hu0, hv0,
    (hang hy).symm, hang hrot, huv⟩

/-- **Isotopies of the plane agree**: between two times of the slab a link cobordism is an isotopy
of the plane from the frame `F` to the frame `G`, with a given relabelling of the darts and of the
circles, exactly when the drawings of the two frames change by an isotopy of the plane only, in the
sense of the proofs, with a relabelling of their codes that does the same to darts and circles. -/
theorem isPlanarIsotopyPiece_iff (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (F : Frame X) (G : Frame Y)
    (d : X.1.Dart ≃ Y.1.Dart) (l : Fin X.1.loops ≃ Fin Y.1.loops) :
    LinkCobordism.IsPlanarIsotopyPiece S a b F G d l ↔
      ∃ M : (X.1.toLinkDiagram X.2).Relabelling (Y.1.toLinkDiagram Y.2),
        S.toSlab.IsPlanarIsotopyPiece a b F.toDrawing G.toDrawing M ∧ darts M = d ∧
          M.circle = l := by
  have hI : Icc a b ⊆ Icc 0 1 := Icc_subset_Icc ha hb
  have ha' : a ∈ Icc a b := left_mem_Icc.2 hab.le
  have hb' : b ∈ Icc a b := right_mem_Icc.2 hab.le
  have hsl {n} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {t} (ht : t ∈ Icc a b) :
      LinkCobordism.IsSliceAt S t L ↔ S.toSlab.IsSliceAt t L.toPeriodOne := by
    rw [← isSliceAt_iff S (hI ht) _ (Equiv.refl _), Link.ofPeriodOne_toPeriodOne]
    rfl
  have hloop {M : (X.1.toLinkDiagram X.2).Relabelling (Y.1.toLinkDiagram Y.2)}
      (hM : S.toSlab.IsPlanarIsotopyPiece a b F.toDrawing G.toDrawing M) {Φ} {e : Fin F.n ≃ Fin G.n}
      (hΦ : LinkCobordism.IsIsotopyPiece S a b Φ) (h0 : Φ a = F.link)
      (h1 : ∀ i s, Φ b i s = G.link (e i) s) (j) :
      (G.loop (M.circle j) : Fin G.n) = e (F.loop j) := by
    obtain ⟨γ, W, -, hfree⟩ := hM
    refine (hfree j).2.trans (eq_final γ hΦ hI (i := F.loop j) ⟨0, ?_⟩ ⟨0, ?_⟩).symm
    · rw [h0]
      exact congrArg (F.link _) (mul_zero _)
    · rw [h1]
      exact congrArg (G.link _) (mul_zero _)
  constructor
  · rintro ⟨Φ, e, hΦ, h0, h1, hD, hd, hl⟩
    have hG : LinkCobordism.IsSliceAt S b G.link := by
      refine ⟨fun x => ((hΦ.2.2 b hb').1 x).trans ?_, fun i s => ?_⟩
      · simp only [Link.mem_carrier, h1]
        exact (e.surjective.exists (p := fun i => ∃ t, G.link i t = x)).symm
      · obtain ⟨i, rfl⟩ := e.surjective i
        rw [← show Φ b i = G.link (e i) from funext (h1 i)]
        exact (hΦ.2.2 b hb').2 i s
    obtain ⟨M, hM⟩ := Canon.LinkCobordism.exists_isPlanarIsotopyPiece_of_isGenericOver hab hI
      (fun t ht => ((hsl ht).1 (hΦ.2.2 t ht)).isGenericOver_univ
        (Diagram.exists_isProjectionOf_iff_isGeneric.1 (hD t ht)))
      F.toDrawing G.toDrawing (h0 ▸ (hsl ha').1 (hΦ.2.2 a ha')) ((hsl hb').1 hG)
    refine ⟨M, hM, Equiv.ext fun x => (eq_darts ha hb hΦ h0 h1 hM (hd x)).symm,
      Equiv.ext fun j => G.loop.injective (Subtype.ext ?_)⟩
    exact (hloop hM hΦ h0 h1 j).trans (hl j).symm
  · rintro ⟨M, hM, rfl, rfl⟩
    obtain ⟨γ, -⟩ := id hM
    obtain ⟨Φ₀, hΦ₀, h0, σ, hσ⟩ := (nonempty_sweep_iff S ha hb _ _).1 ⟨γ⟩
    choose g hg using hσ
    obtain ⟨Φ, hΦ, ha0, hb0⟩ := exists_repaced ha hab hb hΦ₀ fun i => (g i).symm
    replace h0 : Φ a = F.link := ha0.trans (h0.trans (Link.ofPeriodOne_toPeriodOne _))
    let e : Fin F.n ≃ Fin G.n := σ
    have h1 (i s) : Φ b i s = G.link (e i) s := by
      rw [hb0, ← hg, CircleReparam.symm, CircleReparam.toFun_symm]
      exact congrArg (G.link (e i)) (mul_inv_cancel_left₀ (by positivity) s)
    have hD (t) (ht : t ∈ Icc a b) : ∃ D : Diagram.PlaneDiagram F.n, D.IsProjectionOf (Φ t) :=
      Diagram.exists_isProjectionOf_iff_isGeneric.2
        (((hsl ht).1 (hΦ.2.2 t ht)).isGeneric (hM.isGenericOver ht))
    refine ⟨Φ, e, hΦ, h0, h1, hD, fun x => ?_, hloop hM hΦ h0 h1⟩
    obtain ⟨y, hy⟩ := exists_carriesDart hΦ h0 h1 hD hM x
    exact eq_darts ha hb hΦ h0 h1 hM hy ▸ hy

end Frames

end Published3.Links.PlanarIsotopyPiece
