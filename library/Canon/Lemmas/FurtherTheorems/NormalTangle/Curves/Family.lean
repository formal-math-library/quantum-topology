/-
Families of framed tangles of dimension one.
-/
import Canon.Lemmas.FurtherTheorems.NormalTangle.Curves.FramedAt

/-!
# Families of framed tangles

A smooth family of framed tangles is given by the set that it sweeps out in space and time and by
its normal vectors.  Two framed tangles are isotopic exactly when they belong to such a family.

## Main definitions

* `FurtherTheorems.FramedCurves.IsStandard`: vertical lines over a row of points with signs.
* `FurtherTheorems.FramedCurves.IsFamily`: the smooth families of framed tangles.
* `FurtherTheorems.FramedCurves.IsFamily.curves`: the tangle of a family at one time.

## Main statements

* `FurtherTheorems.FramedCurves.IsFamily.isIsotopic`,
  `FurtherTheorems.FramedCurves.IsIsotopic.exists_isFamily`
-/

open Set Filter Topology HigherBord
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace FurtherTheorems

section Slice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*}
  {T : Set (E × ℝ)} {f : E × ℝ → ι → E} {x : E} {u : ℝ}

/-- The curve at one time has a local equation. -/
theorem IsFramedAt.exists_localEquation (h : IsFramedAt T f (x, u)) :
    ∃ (c : ℕ) (F : E × ℝ → Fin c → ℝ), c + 2 = Module.finrank ℝ (E × ℝ) ∧
      IsLocalEquation T (x, u) F ∧ IsLocalEquation {x | (x, u) ∈ T} x (fun x => F (x, u)) ∧
      ∀ e, fderiv ℝ (fun x => F (x, u)) x e = fderiv ℝ F (x, u) (e, 0) := by
  obtain ⟨-, c, F, hc, hF, -, honto⟩ := h.submersive
  have hd : ∀ e, fderiv ℝ (fun x => F (x, u)) x e = fderiv ℝ F (x, u) (e, 0) := fun e => by
    have h1 : HasFDerivAt (fun x : E => (x, u)) (ContinuousLinearMap.inl ℝ E ℝ) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const u x)
    exact congrArg (fun L => L e)
      ((hF.1.differentiable (by simp) (x, u)).hasFDerivAt.comp x h1).fderiv
  refine ⟨c, F, hc, hF, ?_, hd⟩
  obtain ⟨hFs, hsurj, U, hU, hxU, hMU⟩ := hF
  refine ⟨hFs.comp (contDiff_prodMk_left u), fun α => ?_, (fun x : E => (x, u)) ⁻¹' U,
    hU.preimage (continuous_id.prodMk continuous_const), hxU, ?_⟩
  · obtain ⟨w, hw⟩ := hsurj α
    obtain ⟨e, he, he2⟩ := honto w.2 trivial
    refine ⟨w.1 - e.1, ?_⟩
    rw [hd, show ((w.1 - e.1, (0 : ℝ)) : E × ℝ) = w - e from
      Prod.ext rfl (by simp [show e.2 = w.2 from he2]), map_sub, hw, he, sub_zero]
  · ext z
    have := Set.ext_iff.1 hMU (z, u)
    simpa using this

variable [FiniteDimensional ℝ E]

/-- Tangent vectors of the curve at one time are tangent to the family. -/
theorem IsFramedAt.mem_tangentSpace_iff (h : IsFramedAt T f (x, u)) {e : E} :
    e ∈ tangentSpace {x | (x, u) ∈ T} x ↔ IsTangent T (x, u) (e, 0) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨c, F, -, hF, hF', hd⟩ := h.exists_localEquation
  rw [tangentSpace_eq_ker hF' h.mem]
  refine ⟨fun he => hF.isTangent h.mem ((hd e).symm.trans (by simpa using he)), fun he => ?_⟩
  simpa using (hd e).trans (he c F hF)

end Slice

namespace FramedCurves

variable {k : ℕ} {a b : List Bool}

/-- The point of the row at the position `r` and the height `t`. -/
def place (r t : ℝ) : EuclideanSpace ℝ (Fin (k + 2)) :=
  WithLp.toLp 2 (Fin.snoc (Fin.snoc (fun _ => 1 / 2) r) t)

@[simp]
theorem place_height (r t : ℝ) : (place r t : EuclideanSpace ℝ (Fin (k + 2))) height = t := by
  simp [place, height]

@[simp]
theorem place_row (r t : ℝ) : (place r t : EuclideanSpace ℝ (Fin (k + 2))) row = r := by
  simp [place, row]

@[simp]
theorem place_depth (r t : ℝ) (j : Fin k) :
    (place r t : EuclideanSpace ℝ (Fin (k + 2))) (depth j) = 1 / 2 := by
  simp [place, depth]

theorem ext_coords {x y : EuclideanSpace ℝ (Fin (k + 2))} (hh : x height = y height)
    (hr : x row = y row) (hd : ∀ j, x (depth j) = y (depth j)) : x = y := by
  refine PiLp.ext fun i => ?_
  induction i using Fin.lastCases with
  | last => exact hh
  | cast i =>
    induction i using Fin.lastCases with
    | last => exact hr
    | cast j => exact hd j

/-- The standard basis at a point of the given sign. -/
def signFrame (s : Bool) (j : Fin (k + 1)) : EuclideanSpace ℝ (Fin (k + 2)) :=
  (bif s then id else coordReflection row) (EuclideanSpace.single j.castSucc 1)

/-- At the heights in `s` the curves are the vertical lines over points in a row with the signs
`a`. -/
def IsStandard (S : Set (EuclideanSpace ℝ (Fin (k + 2))))
    (g : EuclideanSpace ℝ (Fin (k + 2)) → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2)))
    (s : Set ℝ) (a : List Bool) : Prop :=
  ∃ l : List (ℝ × Bool), l.map Prod.snd = a ∧ l.Pairwise (·.1 < ·.1) ∧ ∀ x, x height ∈ s →
    (x ∈ S ↔ ∃ p ∈ l, x = place p.1 (x height)) ∧
      ∀ p ∈ l, x = place p.1 (x height) → g x = signFrame p.2

/-- A smooth family of framed tangles, one at each time. -/
structure IsFamily (a b : List Bool) (T : Set (EuclideanSpace ℝ (Fin (k + 2)) × ℝ))
    (f : EuclideanSpace ℝ (Fin (k + 2)) × ℝ → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2))) :
    Prop where
  isClosed : IsClosed T
  mem_Ioo (y) (hy : y ∈ T) (i : Fin (k + 1)) : y.1 i.castSucc ∈ Ioo (0 : ℝ) 1
  framed (y) (hy : y ∈ T) : IsFramedAt T f y
  bottom (u : ℝ) : IsStandard {x | (x, u) ∈ T} (fun x => f (x, u)) (Iic 0) a
  top (u : ℝ) : IsStandard {x | (x, u) ∈ T} (fun x => f (x, u)) (Ici 1) b

/-- The framed tangle of a family at one time. -/
def Has (T : Set (EuclideanSpace ℝ (Fin (k + 2)) × ℝ))
    (f : EuclideanSpace ℝ (Fin (k + 2)) × ℝ → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2)))
    (u : ℝ) (M : FramedCurves k a b) : Prop :=
  (∀ x, (x, u) ∈ T ↔ x ∈ M.carrier) ∧
    ∀ x (hx : x ∈ M.carrier), f (x, u) = M.framing.frame ⟨x, hx⟩

theorem eq_of_carrier_eq {M N : FramedCurves k a b} (h : M.carrier = N.carrier)
    (h' : ∀ x (hx : x ∈ M.carrier) (hx' : x ∈ N.carrier),
      M.framing.frame ⟨x, hx⟩ = N.framing.frame ⟨x, hx'⟩) : M = N := by
  obtain ⟨S, h1, h2, F, h3, h4, h5, h6⟩ := M
  obtain ⟨S', h1', h2', G, h3', h4', h5', h6'⟩ := N
  obtain rfl : S = S' := h
  obtain rfl : F = G := NormalFraming.ext (funext fun x => h' x x.2 x.2)
  rfl

theorem Has.eq {T : Set (EuclideanSpace ℝ (Fin (k + 2)) × ℝ)}
    {f : EuclideanSpace ℝ (Fin (k + 2)) × ℝ → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2))} {u : ℝ}
    {M N : FramedCurves k a b} (hM : Has T f u M) (hN : Has T f u N) : M = N :=
  eq_of_carrier_eq (Set.ext fun x => (hM.1 x).symm.trans (hN.1 x)) fun x hx hx' =>
    (hM.2 x hx).symm.trans (hN.2 x hx')

end FramedCurves

open FramedCurves

variable {k : ℕ} {a b : List Bool}

/-- Upright curves with signs are standard. -/
theorem NormalFraming.isStandard {S : Set (EuclideanSpace ℝ (Fin (k + 2)))}
    {F : NormalFraming (k + 1) S} {s : Set ℝ} (hF : F.IsUpright s) {t : ℝ} (ht : t ∈ s)
    (hs : F.HasSigns t a)
    {g : EuclideanSpace ℝ (Fin (k + 2)) → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2))}
    (hg : ∀ x (hx : x ∈ S), g x = F.frame ⟨x, hx⟩) : IsStandard S g s a := by
  obtain ⟨p, hp, hr, hfr⟩ := hs
  have hpt : ∀ i, (p i).1 height = t := fun i => hr.subset (mem_range_self i)
  have hpl : ∀ i r, mapCoord height (fun _ => r) (p i).1 = place ((p i).1 row) r := fun i r =>
    ext_coords (by simp) (by rw [mapCoord_of_ne (Fin.castSucc_ne_last _), place_row]) fun j => by
      rw [mapCoord_of_ne (Fin.castSucc_ne_last _), place_depth, (hfr i).1]
  refine ⟨List.ofFn fun i => ((p i).1 row, a.get i), ?_, ?_, fun x hx => ⟨⟨fun hxS => ?_, ?_⟩, ?_⟩⟩
  · rw [List.map_ofFn]
    exact List.ofFn_get a
  · rw [List.pairwise_ofFn]
    exact fun i j hij => hp hij
  · obtain ⟨h1, -⟩ := hF ⟨x, hxS⟩ hx t ht
    obtain ⟨i, hi⟩ := hr.symm.subset (show (⟨_, h1⟩ : S) ∈ {x | x.1 height = t} by simp)
    refine ⟨_, (List.mem_ofFn' _ _).2 ⟨i, rfl⟩, ext_coords (by simp) ?_ fun j => ?_⟩
    · rw [place_row]
      change x row = (p i).1 row
      rw [hi, mapCoord_of_ne (Fin.castSucc_ne_last _)]
    · rw [place_depth, ← (hfr i).1 j, hi, mapCoord_of_ne (Fin.castSucc_ne_last _)]
  · rintro ⟨_, hp', e⟩
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hp'
    obtain ⟨h1, -⟩ := hF (p i) (hpt i ▸ ht) _ hx
    rw [e, ← hpl]
    exact h1
  · rintro _ hp' e
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hp'
    obtain ⟨h1, h2⟩ := hF (p i) (hpt i ▸ ht) _ hx
    have hxS : x ∈ S := by
      rw [e, ← hpl]
      exact h1
    rw [hg x hxS]
    have e' : (⟨x, hxS⟩ : S) = ⟨_, h1⟩ := Subtype.ext (e.trans (hpl _ _).symm)
    rw [e', h2]
    exact funext fun j => (hfr i).2 j

variable {T : Set (EuclideanSpace ℝ (Fin (k + 2)) × ℝ)}
  {f : EuclideanSpace ℝ (Fin (k + 2)) × ℝ → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2))}

/-- Standard curves are upright. -/
theorem FramedCurves.IsStandard.isUpright {S : Set (EuclideanSpace ℝ (Fin (k + 2)))}
    {g : EuclideanSpace ℝ (Fin (k + 2)) → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2))}
    {s : Set ℝ} (h : IsStandard S g s a) {F : NormalFraming (k + 1) S}
    (hg : ∀ x (hx : x ∈ S), g x = F.frame ⟨x, hx⟩) : F.IsUpright s := by
  obtain ⟨l, -, -, hl⟩ := h
  intro x hx t ht
  obtain ⟨p, hp, e⟩ := (hl x hx).1.1 x.2
  have e' : mapCoord height (fun _ => t) x.1 = place p.1 t := ext_coords (by simp)
    (by rw [mapCoord_of_ne (Fin.castSucc_ne_last _), e]; simp) fun j => by
      rw [mapCoord_of_ne (Fin.castSucc_ne_last _), e]; simp
  have h1 : mapCoord height (fun _ => t) x.1 ∈ S :=
    (hl _ (by simpa using ht)).1.2 ⟨p, hp, by simpa using e'⟩
  refine ⟨h1, ?_⟩
  rw [← hg _ h1, ← hg x.1 x.2, (hl x hx).2 p hp e,
    (hl _ (by simpa using ht)).2 p hp (by simpa using e')]

/-- Standard curves have signs. -/
theorem FramedCurves.IsStandard.hasSigns {S : Set (EuclideanSpace ℝ (Fin (k + 2)))}
    {g : EuclideanSpace ℝ (Fin (k + 2)) → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2))}
    {s : Set ℝ} (h : IsStandard S g s a) {F : NormalFraming (k + 1) S}
    (hg : ∀ x (hx : x ∈ S), g x = F.frame ⟨x, hx⟩) {t : ℝ} (ht : t ∈ s) : F.HasSigns t a := by
  obtain ⟨l, rfl, hp, hl⟩ := h
  have hlen : (l.map Prod.snd).length = l.length := by simp
  have hmem : ∀ i : Fin l.length, place (l.get i).1 t ∈ S := fun i =>
    (hl _ (by simpa using ht)).1.2 ⟨l.get i, l.get_mem i, by simp⟩
  refine ⟨fun i => ⟨place (l.get (i.cast hlen)).1 t, hmem _⟩, fun i j hij => ?_, ?_, fun i =>
    ⟨?_, ?_⟩⟩
  · simp only [place_row]
    exact List.pairwise_iff_get.1 hp _ _ hij
  · ext ⟨x, hx⟩
    constructor
    · rintro ⟨i, hi⟩
      rw [← hi]
      simp
    · intro hxt
      obtain ⟨p, hp, e⟩ := (hl x (by rw [show x height = t from hxt]; exact ht)).1.1 hx
      obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hp
      refine ⟨i.cast hlen.symm, Subtype.ext ?_⟩
      rw [show x height = t from hxt] at e
      exact e.symm
  · simp
  · intro j
    rw [← hg _ (hmem _), (hl _ (by simpa using ht)).2 (l.get (i.cast hlen)) (l.get_mem _) (by simp)]
    simp [signFrame]

/-- The curves of a family at one time. -/
def FramedCurves.IsFamily.curves (h : IsFamily a b T f) (u : ℝ) : FramedCurves k a b :=
  have hframe : ∀ x (hx : (x, u) ∈ T), Submodule.span ℝ (range (f (x, u))) =
      (tangentSpace {x | (x, u) ∈ T} x)ᗮ := fun x hx => by
    have h1 := h.framed _ hx
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩ e he
      rw [real_inner_comm]
      exact h1.inner_eq_zero j (h1.mem_tangentSpace_iff.1 he)
    · obtain ⟨c, F, hc, hF, hF', hd⟩ := h1.exists_localEquation
      have h2 := hF'.finrank_ker_add
      have h3 := Submodule.finrank_add_finrank_orthogonal (tangentSpace {x | (x, u) ∈ T} x)
      rw [tangentSpace_eq_ker hF' hx] at h3 ⊢
      rw [finrank_span_eq_card h1.linearIndependent]
      simp only [Module.finrank_prod, finrank_euclideanSpace, Fintype.card_fin,
        Module.finrank_self] at hc h2 h3 ⊢
      omega
  { carrier := {x | (x, u) ∈ T}
    isClosed_carrier := h.isClosed.preimage (continuous_id.prodMk continuous_const)
    mem_Ioo := fun x hx => h.mem_Ioo (x, u) hx
    framing := {
      isSubmanifold := fun x hx => by
        obtain ⟨c, F, hc, -, hF', -⟩ := (h.framed _ hx).exists_localEquation
        simp only [Module.finrank_prod, finrank_euclideanSpace, Fintype.card_fin,
          Module.finrank_self] at hc
        obtain rfl : c = k + 1 := by omega
        exact ⟨_, hF'⟩
      frame := fun x => f (x.1, u)
      continuous_frame := continuous_iff_continuousAt.2 fun x =>
        (h.framed _ x.2).continuousWithinAt.tendsto.comp (tendsto_nhdsWithin_iff.2
          ⟨(continuous_subtype_val.prodMk continuous_const).continuousAt, .of_forall fun y => y.2⟩)
      linearIndependent_frame := fun x => (h.framed _ x.2).linearIndependent
      span_frame := fun x => hframe x.1 x.2 }
    isUpright_bottom := (h.bottom u).isUpright fun _ _ => rfl
    isUpright_top := (h.top u).isUpright fun _ _ => rfl
    hasSigns_bottom := (h.bottom u).hasSigns (fun _ _ => rfl) self_mem_Iic
    hasSigns_top := (h.top u).hasSigns (fun _ _ => rfl) self_mem_Ici }

theorem FramedCurves.IsFamily.has_curves (h : IsFamily a b T f) (u : ℝ) : Has T f u (h.curves u) :=
  ⟨fun _ => Iff.rfl, fun _ _ => rfl⟩

/-- The framed tangles of a family are isotopic. -/
theorem FramedCurves.IsFamily.isIsotopic (h : IsFamily a b T f) {M N : FramedCurves k a b}
    (hM : Has T f 0 M) (hN : Has T f 1 N) : M.IsIsotopic N := by
  have ht : track h.curves = T := rfl
  refine ⟨h.curves, (h.has_curves 0).eq hM, (h.has_curves 1).eq hN, h.isClosed, fun y hy =>
    (h.framed y hy).submersive, ?_⟩
  exact continuous_iff_continuousAt.2 fun y =>
    (h.framed _ y.2).continuousWithinAt.tendsto.comp (tendsto_nhdsWithin_iff.2
          ⟨continuous_subtype_val.continuousAt, .of_forall fun y => y.2⟩)

/-- An isotopy is a family. -/
theorem FramedCurves.IsIsotopic.exists_isFamily {M N : FramedCurves k a b} (h : M.IsIsotopic N) :
    ∃ T f, IsFamily a b T f ∧ Has T f 0 M ∧ Has T f 1 N := by
  classical
  obtain ⟨F, rfl, rfl, hc, hs, hf⟩ := h
  let f : EuclideanSpace ℝ (Fin (k + 2)) × ℝ → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2)) :=
    fun y => if h : y.1 ∈ (F y.2).carrier then (F y.2).framing.frame ⟨y.1, h⟩ else 0
  have hf' : ∀ u x (hx : x ∈ (F u).carrier), f (x, u) = (F u).framing.frame ⟨x, hx⟩ := fun u x hx =>
    dif_pos hx
  have hfr :
    ∀ y ∈ track F, IsFramedAt (track F) (fun _ => (0 : Empty → EuclideanSpace ℝ (Fin (k + 2)))) y :=
    fun y hy => ⟨hs y hy, continuousWithinAt_const, linearIndependent_empty_type, fun j => j.elim⟩
  refine ⟨track F, f, ⟨hc, fun y hy => (F y.2).mem_Ioo y.1 hy, fun y hy => ⟨hs y hy, ?_, ?_, ?_⟩,
    fun u =>
      (F u).isUpright_bottom |> (NormalFraming.isStandard · self_mem_Iic (F u).hasSigns_bottom
      (hf' u)), fun u =>
      (F u).isUpright_top |> (NormalFraming.isStandard · self_mem_Ici (F u).hasSigns_top
      (hf' u))⟩, ⟨fun _ => Iff.rfl, hf' 0⟩, fun _ => Iff.rfl, hf' 1⟩
  · have h1 := hf.continuousAt (x := ⟨y, hy⟩)
    refine (continuousWithinAt_iff_continuousAt_domRestrict f hy).2
      (h1.congr (.of_forall fun z => ?_))
    exact (hf' z.1.2 z.1.1 z.2).symm
  · rw [hf' y.2 y.1 hy]
    exact (F y.2).framing.linearIndependent_frame _
  · intro j e he
    have h1 : e ∈ tangentSpace {x | (x, y.2) ∈ track F} y.1 := (hfr y hy).mem_tangentSpace_iff.2 he
    have h2 : f y j ∈ (tangentSpace (F y.2).carrier y.1)ᗮ := by
      rw [← (F y.2).framing.span_frame ⟨y.1, hy⟩, hf' y.2 y.1 hy]
      exact Submodule.subset_span (mem_range_self j)
    rw [real_inner_comm]
    exact h2 e h1

end FurtherTheorems
