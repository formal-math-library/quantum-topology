import Canon.DefectTQFT.Gray.Presentation
import Canon.Lemmas.DefectTQFT.Gray.Engine.BallSeat
import Canon.Lemmas.FurtherTheory.DefectColours.Balls

/-!
# States of the spheres of a presentation

A state of the theory of colourings on the sphere of two sequences of lines is a colour for each
line at the bottom and one for each line at the top. At the outer boundary of a ball the lines of
the sphere keep their order in the middle coordinate.

## Main definitions

* `FurtherTheory.DefectColours.lineState`: the state with given colours at the lines.

## Main results

* `FurtherTheory.DefectColours.state_eq_lineState_iff`, `exists_lineState`, `sitsAt_outer`.
-/

open Finset DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.ColourModel

noncomputable section

universe u

namespace FurtherTheory.DefectColours

variable {D : DefectTQFT.DefectData.{u} 3} {A : AdjacencyReading D}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {glyph : Glyph A G} [DrawsLines glyph]
  (P : Presentation glyph) {Γ : Type} [Inhabited Γ]
  {a b : D.Label 3} {f g : SurfaceWord A.data a b} (X X' : StepSequence G f g)

/-- The colour at a point of the cube's boundary: `s j` at the end of the `j`-th of `n` lines on
the bottom, counted from the side `1` of the middle coordinate, and `t j` at that of the `j`-th of
`n'` on the top. -/
def endColour (n n' : ℕ) (s t : ℕ → Γ) (r : Fin 3 → ℝ) : Γ :=
  if r 2 = 0 then s ⌊(1 - r 1) * n⌋₊ else t ⌊(1 - r 1) * n'⌋₊

/-- The state of the sphere of `X` and `X'` with the colours `s` at the lines of `X` on the bottom
and `t` at those of `X'` on the top, each in the order of the sequence. -/
def lineState (s t : ℕ → Γ) : State (P.sphere X X') Γ :=
  State.ofFun _ fun v =>
    open Classical in
    if h : v ∈ (P.sphere X X').complex.vertices then
      endColour X.gens.length X'.gens.length s t
        ((P.sphereChart X X').toHomeomorph (vertexPoint h)).1
    else default

/-- A low point of an object is a vertex. -/
theorem eq_vertexPoint {N : DefectObj D} {x : N.complex.Space}
    (hx : IsLow N.complex (N.complex.support x.1)) :
    ∃ (v : ℕ) (hv : v ∈ N.complex.vertices), IsLow N.complex {v} ∧ x = vertexPoint hv := by
  obtain ⟨v, hv⟩ := exists_eq_singleton_of_isLow hx
  have hl : IsLow N.complex {v} := hv ▸ hx
  refine ⟨v, hl.mem_vertices, hl, Subtype.ext (funext fun w => ?_)⟩
  rcases eq_or_ne w v with rfl | hw
  · have := sum_eq_one N.complex x (s := {w})
      (singleton_subset_iff.2 (N.complex.finite_vertices.mem_toFinset.2 hl.mem_vertices)) hv.subset
    simpa using this
  · rw [eq_zero_of_support_subset x hv.subset (by simpa using hw)]
    simp [Pi.single_eq_of_ne hw]

/-- The points at the lines of a sphere lie on the boundary of the cube. -/
theorem linePoint_mem (i : Fin X.gens.length ⊕ Fin X'.gens.length) :
    Sum.elim (fun j : Fin X.gens.length => lineAt X j 0)
        (fun j : Fin X'.gens.length => lineAt X' j 1) i ∈
      lineSet cubeBoundary (sphereMark glyph X X') :=
  ((isRods_sphere X X').mem_iff _).2 ⟨i, by
    rcases i with j | j <;> simp [lineAt, Sum.elim_inl, Sum.elim_inr]⟩

/-- The end of a line on the sphere. -/
def linePoint (i : Fin X.gens.length ⊕ Fin X'.gens.length) : (P.sphere X X').complex.Space :=
  (P.sphereChart X X').toHomeomorph.symm ⟨_, (linePoint_mem (glyph := glyph) X X' i).1⟩

/-- Where the end of a line is drawn. -/
theorem chart_linePoint (i : Fin X.gens.length ⊕ Fin X'.gens.length) :
    ((P.sphereChart X X').toHomeomorph (linePoint P X X' i)).1 =
      Sum.elim (fun j : Fin X.gens.length => lineAt X j 0)
        (fun j : Fin X'.gens.length => lineAt X' j 1) i :=
  congrArg Subtype.val ((P.sphereChart X X').toHomeomorph.apply_symm_apply _)

/-- The end of a line is a low point. -/
theorem isLow_linePoint (i : Fin X.gens.length ⊕ Fin X'.gens.length) :
    IsLow (P.sphere X X').complex ((P.sphere X X').complex.support (linePoint P X X' i).1) := by
  rw [isLow_iff (P.sphereChart X X'), chart_linePoint]
  exact linePoint_mem X X' i

/-- The index of a line is read from its middle coordinate. -/
theorem floor_lineY {n j : ℕ} (hj : j < n) : ⌊(1 - lineY n j) * n⌋₊ = j := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) hj).ne'
  rw [show (1 - lineY n j) * n = (j : ℝ) + 1 / 2 by unfold lineY; field_simp; ring,
    Nat.floor_eq_iff (by positivity)]
  constructor <;> linarith

/-- The colours of the state at the ends of the lines. -/
theorem valueAt_lineState (s t : ℕ → Γ) (i : Fin X.gens.length ⊕ Fin X'.gens.length) :
    (lineState P X X' s t).valueAt (linePoint P X X' i) =
      Sum.elim (fun j : Fin X.gens.length => s j) (fun j : Fin X'.gens.length => t j) i := by
  obtain ⟨v, hv, hl, he⟩ := eq_vertexPoint (isLow_linePoint P X X' i)
  have hc := chart_linePoint P X X' i
  rw [he] at hc ⊢
  rw [Colouring.valueAt_eq _ (by rwa [support_vertexPoint]) (a := v)
      (by rw [support_vertexPoint]; simp)]
  show (State.ofFun _ _).toFun v = _
  rw [State.ofFun_apply _ hl, dif_pos hv, hc]
  rcases i with j | j <;> simp [endColour, lineAt, floor_lineY j.isLt]

/-- A state is the one with given colours if it has them at the ends of the lines. -/
theorem state_eq_lineState_iff (σ : State (P.sphere X X') Γ) (s t : ℕ → Γ) :
    σ = lineState P X X' s t ↔
      (∀ j : Fin X.gens.length, σ.valueAt (linePoint P X X' (.inl j)) = s j) ∧
        ∀ j : Fin X'.gens.length, σ.valueAt (linePoint P X X' (.inr j)) = t j := by
  constructor
  · rintro rfl
    exact ⟨fun j => valueAt_lineState P X X' s t _, fun j => valueAt_lineState P X X' s t _⟩
  · rintro ⟨h, h'⟩
    refine Colouring.ext_low fun v hv => ?_
    have hx : IsLow (P.sphere X X').complex
        ((P.sphere X X').complex.support (vertexPoint hv.mem_vertices).1) := by
      rwa [support_vertexPoint]
    obtain ⟨i, hi⟩ := ((isRods_sphere X X').mem_iff _).1 ((isLow_iff (P.sphereChart X X') _).1 hx)
    have hiv : vertexPoint hv.mem_vertices = linePoint P X X' i := by
      refine (P.sphereChart X X').toHomeomorph.injective (Subtype.ext ?_)
      rw [chart_linePoint]
      rcases i with j | j <;> simpa [lineAt] using hi
    have key : σ.valueAt (linePoint P X X' i) =
        (lineState P X X' s t).valueAt (linePoint P X X' i) := by
      rw [valueAt_lineState]
      rcases i with j | j
      exacts [h j, h' j]
    rw [← hiv, Colouring.valueAt_eq _ hx (a := v) (by rw [support_vertexPoint]; simp),
      Colouring.valueAt_eq _ hx (a := v) (by rw [support_vertexPoint]; simp)] at key
    exact key

/-- Line states are equal exactly if the colours agree at the lines. -/
theorem lineState_eq_iff (s t s' t' : ℕ → Γ) :
    lineState P X X' s t = lineState P X X' s' t' ↔
      (∀ j < X.gens.length, s j = s' j) ∧ ∀ j < X'.gens.length, t j = t' j := by
  rw [state_eq_lineState_iff]
  simp [valueAt_lineState, Fin.forall_iff]

/-- Every state is a line state. -/
theorem exists_lineState (σ : State (P.sphere X X') Γ) :
    ∃ s t : ℕ → Γ, σ = lineState P X X' s t := by
  refine ⟨fun j => if h : j < X.gens.length then σ.valueAt (linePoint P X X' (.inl ⟨j, h⟩))
      else default,
    fun j => if h : j < X'.gens.length then σ.valueAt (linePoint P X X' (.inr ⟨j, h⟩))
      else default, (state_eq_lineState_iff P X X' σ _ _).2 ⟨fun j => ?_, fun j => ?_⟩⟩ <;> simp

variable {W : StratifiedComplex D.Label 0} {S : Set (Fin 3 → ℝ)}
  {μ : (Fin 3 → ℝ) → Mark D.Label} {nrm : (Fin 3 → ℝ) → List (Fin 3 → ℝ)}
  {ι : Type} {p q : ι → Fin 3 → ℝ}

/-- The state that a colouring of a ball gives on a sphere attached to it: each line has the
colour of the segment where its end sits. -/
theorem state_of_ports (φ : W.PictureIso S μ nrm) {e : Colouring W Γ ≃ (ι → Γ)}
    (he : ∀ (F : Colouring W Γ) (y : W.Space) (i : ι),
      (φ.toHomeomorph y).1 ∈ segment ℝ (p i) (q i) → F.valueAt y = e F i)
    (h : IsRods (lineSet S μ) p q) (m : ℕ → ℕ) (lo : Fin X.gens.length → ι)
    (up : Fin X'.gens.length → ι)
    (hlo : ∀ j, ∃ r, φ.SitsAt m (linePoint P X X' (.inl j)) r ∧
      r ∈ segment ℝ (p (lo j)) (q (lo j)))
    (hup : ∀ j, ∃ r, φ.SitsAt m (linePoint P X X' (.inr j)) r ∧
      r ∈ segment ℝ (p (up j)) (q (up j))) (F : Colouring W Γ) (s t : ℕ → Γ) :
    State.ofFun (P.sphere X X') (fun v => F.toFun (m v)) = lineState P X X' s t ↔
      (∀ j, e F (lo j) = s j) ∧ ∀ j, e F (up j) = t j := by
  rw [state_eq_lineState_iff]
  refine and_congr (forall_congr' fun j => ?_) (forall_congr' fun j => ?_)
  · obtain ⟨r, hr, hi⟩ := hlo j
    rw [valueAt_port φ he h F (isLow_linePoint P X X' _) hr hi]
  · obtain ⟨r, hr, hi⟩ := hup j
    rw [valueAt_port φ he h F (isLow_linePoint P X X' _) hr hi]

variable {M N : DefectObj D} {Wb : DefectBordism M N} {size : Fin 3 → ℝ}
  {holes : List (Fin 3 → ℝ)} {ν : (Fin 3 → ℝ) → Mark D.Label}

/-- At the outer boundary of a ball the lines of a horizontal face keep their order: the `j`-th
point of the sphere there sits at the `j`-th point of the picture. -/
theorem sitsAt_outer {φ : Wb.complex.PictureIso (boxWithHoles size holes) μ nrm}
    {ψ : N.complex.PictureIso cubeBoundary ν fun r => [cubeOutward r]}
    (h : φ.IsOuterBoundary ψ Wb.outMap size) (hs : ∀ i, 0 < size i) (up : Bool) {n : ℕ}
    (x : Fin n → N.complex.Space) (R : Fin n → Fin 3 → ℝ)
    (hx : ∀ j, (ψ.toHomeomorph (x j)).1 2 = if up then 1 else 0)
    (hlow : ∀ j, IsLow N.complex (N.complex.support (x j).1))
    (hxy : StrictAnti fun j => (ψ.toHomeomorph (x j)).1 1) (hRy : StrictAnti fun j => R j 1)
    (hR : ∀ r ∈ lineSet (boxWithHoles size holes) μ,
      r 2 = (if up then size 2 else 0) → ∃ j, r = R j) (j : Fin n) :
    φ.SitsAt Wb.outMap (x j) (R j) := by
  obtain ⟨e, e', he, hstr, huniq⟩ := h.exists_seat hs
  set k : Fin 2 × Bool := (1, up)
  set π : Fin 3 × Bool := (k.1.succ, k.2)
  have hP := he.facetPair π
  set pt : Fin n → Fin 3 → ℝ := fun j => (ψ.toHomeomorph (x j)).1
  have hpt : ∀ j, pt j ∈ cubeFacet π := fun j =>
    ⟨⟨fun i => ((ψ.toHomeomorph (x j)).2.1 i).1, fun i => ((ψ.toHomeomorph (x j)).2.1 i).2⟩,
      by simpa [π, k, pt] using hx j⟩
  -- the level of the image depends on the level alone, and increases with it
  set e1 : ℝ → ℝ := fun y => e (facePoint k 0 y) 1
  have hface : ∀ y ∈ Set.Icc (0 : ℝ) 1, facePoint k 0 y ∈ cubeFacet π := fun y hy =>
    facePoint_mem (Set.left_mem_Icc.2 zero_le_one) hy
  have hinto : ∀ r ∈ cubeFacet π, ∀ (i : Fin 3) (c : Bool), r i = (if c then 1 else 0) →
      e r i = if c then 1 else 0 := fun r hr i c hi =>
    (hP.map_mem (i, c) ⟨hr, hr.1, hi⟩).2
  have hmono : StrictMonoOn e1 (Set.Icc 0 1) := by
    have hcont : ContinuousOn e1 (Set.Icc 0 1) := by
      refine (continuous_apply (1 : Fin 3)).comp_continuousOn
        (hP.pa_map.continuousOn.comp ?_ hface)
      exact (continuous_pi fun i => by
        simp only [facePoint]
        split_ifs <;> fun_prop).continuousOn
    have h0 : e1 0 = 0 := hinto _ (hface 0 (by simp)) 1 false (by simp [facePoint, k, levelCoord])
    have h1 : e1 1 = 1 := hinto _ (hface 1 (by simp)) 1 true (by simp [facePoint, k, levelCoord])
    refine hcont.strictMonoOn_of_injOn_Icc zero_le_one (by rw [h0, h1]; exact zero_le_one) ?_
    intro y hy z hz hyz
    have : e (facePoint k 0 y) = e (facePoint k 0 z) := by
      funext i
      fin_cases i
      · show e _ 0 = e _ 0
        rw [hinto _ (hface y hy) 0 false (facePoint_zero _ _ _),
          hinto _ (hface z hz) 0 false (facePoint_zero _ _ _)]
      · exact hyz
      · show e _ 2 = e _ 2
        rw [hinto _ (hface y hy) 2 up (hface y hy).2, hinto _ (hface z hz) 2 up (hface z hz).2]
    have := congrArg e' this
    rw [hP.inv_map _ (hface y hy), hP.inv_map _ (hface z hz)] at this
    simpa [facePoint, k, levelCoord] using congrFun this 1
  -- the place of each point
  have hsit : ∀ j, φ.SitsAt Wb.outMap (x j) fun i => size i * e (pt j) i := fun j => by
    obtain ⟨r, hr, -⟩ := h.exists_sitsAt (x j)
    rwa [← huniq _ r hr]
  have hidx : ∀ j, ∃ l, (fun i => size i * e (pt j) i) = R l := fun j => by
    refine hR _ ⟨?_, ?_⟩ ?_
    · obtain ⟨y, -, hy⟩ := hsit j
      exact hy ▸ (φ.toHomeomorph y).2
    · rw [hstr _ (ψ.toHomeomorph (x j)).2]
      exact ((isLow_iff ψ _).1 (hlow j)).2
    · show size 2 * e (pt j) 2 = _
      rw [hinto _ (hpt j) 2 up (hpt j).2]
      cases up <;> simp
  choose σ hσ using hidx
  have hlevel : ∀ j, size 1 * e1 (pt j 1) = R (σ j) 1 := fun j => by
    rw [← hσ j]
    have hy : pt j 1 ∈ Set.Icc (0 : ℝ) 1 := (ψ.toHomeomorph (x j)).2.1 1
    refine congrArg (size 1 * ·) (he.lines k (pt j) (hpt j) _ (hface _ hy) (fun i hi => ?_) 1
      (by decide))
    rw [← congrFun (facePoint_self (hpt j)) i]
    simp [facePoint, k, levelCoord, hi]
  have hσm : StrictMono σ := fun i l hil => by
    by_contra hle
    have h1 : R (σ i) 1 ≤ R (σ l) 1 := hRy.antitone (not_lt.1 hle)
    have h2 := hmono ((ψ.toHomeomorph (x l)).2.1 1) ((ψ.toHomeomorph (x i)).2.1 1) (hxy hil)
    rw [← hlevel, ← hlevel] at h1
    exact absurd h1 (not_le.2 (mul_lt_mul_of_pos_left h2 (hs 1)))
  rw [← DefectTQFT.eq_self_of_strictMono_fin hσm j, ← hσ,
    DefectTQFT.eq_self_of_strictMono_fin hσm j]
  exact hsit j

end FurtherTheory.DefectColours

end
