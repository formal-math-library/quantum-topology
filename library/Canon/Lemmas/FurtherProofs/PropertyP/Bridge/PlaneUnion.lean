/-
Parts over the plane which are put together from two pieces.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.CollarPlane
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.NeckLift
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PartUnion
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PlanePieces

/-!
# Unions of parts over the plane

The coverings over two overlapping parts of the plane are parts of a larger piece.  If points over
one point of the plane have one orbit there, then the covering over the union is a part, too.

## Main definitions

* `FurtherProofs.PropertyP.SurfaceNeck.IsPlaneCopy`: a part which is another one after a map of
  the plane.

## Main results

* `FurtherProofs.PropertyP.SurfaceNeck.exists_planeUnion`
* `FurtherProofs.PropertyP.SurfaceNeck.exists_planeJoin`: two copies of one part are joined.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Module TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP.SurfaceNeck

variable {K : SurfaceNeck} {F F' : Fin 2 → ℂ → ℂ} {O O' : Opens ℂ}

/-- Over the part `P` of the plane, `σ` is the copy `χ` after the map `φ` of the plane. -/
def IsPlaneCopy {h : IsPlaneLabelling F O} {h' : IsPlaneLabelling F' O'}
    {X : Piece (Fin 2 → ℤˣ) pairTwist} (σ : K.planePiece h → X) (χ : K.planePiece h' → X)
    (φ : ℂ → ℂ) (P : Set ℂ) : Prop :=
  ∀ (U : Opens (K.planePiece h)) (hU : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ U, g • x ∈ U),
    (∀ x ∈ U, (K.planeBase h x).1 ∈ P) →
    ∃ κ : (K.planePiece h).restrict U hU → K.planePiece h', Piece.IsPart κ ∧
      Piece.CarriesField κ (fun x : U => normalField K.normal (K.planeBase h x).2)
        (fun x => normalField K.normal (K.planeBase h' x).2) ∧
      ∀ x : U, K.planeBase h' (κ x) = (φ (K.planeBase h x).1, (K.planeBase h x).2) ∧ χ (κ x) = σ x

/-- The covering over a connected part of the plane. -/
theorem isConnected_planePiece (h : IsPlaneLabelling F O) (hO : IsPreconnected (O : Set ℂ)) :
    (K.planePiece h).IsConnected :=
  IsLabelling.isConnected (hA := K.isLabelling_plane h) (hE := finrank_neck)
    (he := K.isLocalFrameOn) (by
    convert hO.prod (isPreconnected_univ (α := K)) using 1
    ext p
    exact (and_true _).symm.to_iff)

/-- The covering over a smaller part of the plane. -/
theorem exists_planeInclusion (h : IsPlaneLabelling F O) (h' : IsPlaneLabelling F O')
    (hO : O' ≤ O) :
    ∃ m : K.planePiece h' → K.planePiece h, (∀ x, K.planeBase h (m x) = K.planeBase h' x) ∧
      Piece.IsPart m ∧ Piece.CarriesField m (fun x => normalField K.normal (K.planeBase h' x).2)
        fun x => normalField K.normal (K.planeBase h x).2 :=
  (K.isLabelling_plane h).exists_inclusion (K.isLabelling_plane h') (fun _ hp => hO hp) finrank_neck
    K.isLocalFrameOn fun p => normalField K.normal p.2

/-- The elements of the group respect the complex structure. -/
theorem carriesField_smul (h : IsPlaneLabelling F O) (g : Fin 2 → ℤˣ) :
    Piece.IsPart (fun x : K.planePiece h => g • x) ∧
      Piece.CarriesField (fun x : K.planePiece h => g • x)
        (fun x => normalField K.normal (K.planeBase h x).2)
        fun x => normalField K.normal (K.planeBase h x).2 :=
  ⟨(Piece.isEmbedding_smul _ g).isPart, (Piece.isEmbedding_smul _ g).carriesField fun x => by
    rw [planeBase_smul]⟩

/-- **Parts over the plane are put together** from two pieces `r i` if these meet exactly in the
points over one point of the plane. -/
theorem exists_planeUnion {O' : Bool → Opens ℂ} (h : IsPlaneLabelling F O)
    (h' : ∀ i, IsPlaneLabelling F (O' i)) (hO : ∀ w, w ∈ O ↔ ∃ i, w ∈ O' i)
    (hc : IsPreconnected {w | w ∈ O' false ∧ w ∈ O' true}) {X : Piece (Fin 2 → ℤˣ) pairTwist}
    {r : ∀ i, K.planePiece (h' i) → X} (hr : ∀ i, Piece.IsPart (r i))
    (h₁ : ∀ x y, K.planeBase (h' false) x = K.planeBase (h' true) y →
      ∃ g : Fin 2 → ℤˣ, r false x = g • r true y)
    (h₂ : ∀ x y, r false x = r true y → K.planeBase (h' false) x = K.planeBase (h' true) y) :
    ∃ σ : K.planePiece h → X, Piece.IsPart σ ∧ range σ = ⋃ i, range (r i) ∧
      ∀ i {U : Opens (K.planePiece h)} (hU : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ U, g • x ∈ U),
        (∀ x ∈ U, (K.planeBase h x).1 ∈ O' i) →
        ∃ ι : (K.planePiece h).restrict U hU → K.planePiece (h' i), Piece.IsPart ι ∧
          Piece.CarriesField ι (fun x : U => normalField K.normal (K.planeBase h x).2)
            (fun x => normalField K.normal (K.planeBase (h' i) x).2) ∧
          ∀ x : U, K.planeBase (h' i) (ι x) = K.planeBase h x ∧ r i (ι x) = σ x := by
  -- the intersection
  let D : Opens ℂ := O' false ⊓ O' true
  have hD : IsPlaneLabelling F D := ⟨fun i => ((h' false).contDiffOn i).mono fun _ hw => hw.1,
    fun i w hw => (h' false).ne_zero i w hw.1⟩
  have hDc : (K.planePiece hD).IsConnected := isConnected_planePiece hD hc
  have hl := fun i => exists_planeInclusion (K := K) h (h' i) fun w hw => (hO w).2 ⟨i, hw⟩
  choose l hlb hl hls using hl
  obtain ⟨d₀, hd₀b, hd₀, -⟩ := exists_planeInclusion (K := K) (h' false) hD fun w hw => hw.1
  obtain ⟨d₁, hd₁b, hd₁, -⟩ := exists_planeInclusion (K := K) (h' true) hD fun w hw => hw.2
  obtain ⟨k, hk⟩ := hDc.exists_smul_eq ((hl false).comp hd₀) ((hl true).comp hd₁) fun x => by
    have h1 : K.planeBase h (l true (d₁ x)) = K.planeBase h (l false (d₀ x)) := by
      rw [hlb, hlb, hd₀b, hd₁b]
    exact (planeBase_eq_iff.1 h1).imp fun _ h => h.symm
  obtain ⟨g, hg⟩ := hDc.exists_smul_eq ((hr false).comp hd₀) ((hr true).comp hd₁) fun x =>
    h₁ _ _ ((hd₀b x).trans (hd₁b x).symm)
  -- the pieces are moved by elements of the group
  let l' : ∀ i, K.planePiece (h' i) → K.planePiece h
    | false => l false
    | true => fun x => k • l true x
  let r' : ∀ i, K.planePiece (h' i) → X
    | false => r false
    | true => fun x => g • r true x
  have hl' : ∀ i, Piece.IsPart (l' i)
    | false => hl false
    | true => (carriesField_smul h k).1.comp (hl true)
  have hr' : ∀ i, Piece.IsPart (r' i)
    | false => hr false
    | true => (Piece.isEmbedding_smul X g).isPart.comp (hr true)
  have hd : ∀ x, (K.planeBase (h' false) x).1 ∈ O' true → ∃ x', d₀ x' = x := fun x hx => by
    obtain ⟨y, hy⟩ := exists_planeBase_eq (h := hD) (p := K.planeBase (h' false) x)
      ⟨planeBase_mem x, hx⟩
    obtain ⟨e, he⟩ := planeBase_eq_iff.1 ((hd₀b y).trans hy)
    exact ⟨e • y, (hd₀.map_smul e y).trans he⟩
  have key : ∀ x y, l' false x = l' true y ↔ r' false x = r' true y := fun x y => by
    have h3 : K.planeBase (h' false) x = K.planeBase (h' true) y →
        (l' false x = l' true y ↔ r' false x = r' true y) := fun hxy => by
      obtain ⟨x', rfl⟩ := hd x (hxy ▸ planeBase_mem y)
      have h4 : l' false (d₀ x') = l' true (d₁ x') := hk x'
      have h5 : r' false (d₀ x') = r' true (d₁ x') := hg x'
      rw [h4, h5, (hl' true).injective.eq_iff, (hr' true).injective.eq_iff]
    refine ⟨fun hxy => (h3 ?_).1 hxy, fun hxy => (h3 ?_).2 hxy⟩
    · have h4 := congrArg (K.planeBase h) hxy
      have h5 : K.planeBase h (l' true y) = K.planeBase (h' true) y := (planeBase_smul _ _).trans
        (hlb true y)
      exact (hlb false x).symm.trans (h4.trans h5)
    · have h4 : r false x = r true (g • y) := hxy.trans ((hr true).map_smul g y).symm
      exact (h₂ _ _ h4).trans (planeBase_smul g y)
  have hl's : ∀ i, Piece.CarriesField (l' i)
      (fun x => normalField K.normal (K.planeBase (h' i) x).2)
      fun x => normalField K.normal (K.planeBase h x).2
    | false => hls false
    | true => (carriesField_smul h k).2.comp (hls true) (carriesField_smul h k).1 (hl true)
  have hl'b : ∀ i x, K.planeBase h (l' i x) = K.planeBase (h' i) x
    | false, x => hlb false x
    | true, x => (planeBase_smul _ _).trans (hlb true x)
  have hlr : ∀ i x, (K.planeBase h x).1 ∈ O' i → x ∈ range (l' i) := fun i x hx => by
    obtain ⟨y, hy⟩ := exists_planeBase_eq (h := h' i) hx
    obtain ⟨e, he⟩ := planeBase_eq_iff.1 ((hl'b i y).trans hy)
    exact ⟨e • y, ((hl' i).map_smul e y).trans he⟩
  obtain ⟨c, hc'⟩ : ∃ c : Bool → Fin 2 → ℤˣ, ∀ i x, r' i x = r i (c i • x) :=
    ⟨fun i => cond i g 1, fun i x => by
      cases i
      · exact congrArg (r false) (one_smul _ x).symm
      · exact ((hr true).map_smul g x).symm⟩
  obtain ⟨σ, hσ, hσl, hσr⟩ := Piece.exists_partUnion hl' hr' (fun a b x y => by
    cases a <;> cases b
    · rw [(hl' false).injective.eq_iff, (hr' false).injective.eq_iff]
    · exact key x y
    · exact eq_comm.trans ((key y x).trans eq_comm)
    · rw [(hl' true).injective.eq_iff, (hr' true).injective.eq_iff]) (V := ⊤) (fun _ _ _ => trivial)
      (eq_univ_of_forall fun x => by
        obtain ⟨i, hi⟩ := (hO _).1 (planeBase_mem x)
        exact mem_iUnion_of_mem i (hlr i x hi)).symm
  have hσ' : Piece.IsPartOn (fun x => σ ⟨x, trivial⟩) ((⊤ : Opens (K.planePiece h)) : Set _) :=
    Piece.isPartOn_iff_isPart_restrict.2 hσ
  refine ⟨fun x => σ ⟨x, trivial⟩, Piece.isPartOn_univ.1 hσ', ?_, fun i U hU hUi => ?_⟩
  · refine Eq.trans ?_ (hσr.trans (iUnion_congr fun i => ?_))
    · exact Subset.antisymm (range_subset_iff.2 fun x => ⟨_, rfl⟩)
        (range_subset_iff.2 fun x => ⟨x.1, rfl⟩)
    · refine Subset.antisymm (range_subset_iff.2 fun x => ⟨_, (hc' i x).symm⟩)
        (range_subset_iff.2 fun x => ⟨(c i)⁻¹ • x, ?_⟩)
      rw [hc', smul_inv_smul]
  · obtain ⟨ι, hι, hιp, hιs⟩ := (hl' i).exists_inverse (hl's i) U hU fun x hx => hlr i x (hUi x hx)
    refine ⟨fun x => c i • ι x, (carriesField_smul (h' i) (c i)).1.comp hιp,
      (carriesField_smul (h' i) (c i)).2.comp hιs (carriesField_smul (h' i) (c i)).1 hιp,
      fun x => ⟨?_, ?_⟩⟩
    · rw [planeBase_smul, ← hl'b, hι]
    · rw [← hc', ← hσl i (ι x) trivial]
      exact congrArg σ (Subtype.ext (hι x))

/-- Holomorphic maps whose derivative is a square lift. -/
theorem exists_squareMap (h : IsPlaneLabelling F O) (h' : IsPlaneLabelling F' O') {φ c : ℂ → ℂ}
    (hφ : MapsTo φ O O') (hφi : InjOn φ O) (hφs : ContDiffOn ℝ ∞ φ O) (hc : ContDiffOn ℝ ∞ c O)
    (hφc : ∀ w ∈ O, c w ≠ 0 ∧ HasDerivAt φ (c w ^ 2) w)
    (hF : ∀ i, IsSquareTimes O (F i) fun w => F' i (φ w)) :
    ∃ m : K.planePiece h → K.planePiece h', Piece.IsPart m ∧
      Piece.CarriesField m (fun x => normalField K.normal (K.planeBase h x).2)
        (fun x => normalField K.normal (K.planeBase h' x).2) ∧
      ∀ x, K.planeBase h' (m x) = (φ (K.planeBase h x).1, (K.planeBase h x).2) := by
  refine exists_planeMap h h' hφ hφi hφs hc (fun w hw => ?_) hF
  obtain ⟨h0, h1⟩ := hφc w hw
  have h2 : c w ^ 2 * (starRingEnd ℂ) (c w * c w) = ((‖c w‖ ^ 4 : ℝ) : ℂ) := by
    rw [← sq, Complex.mul_conj', norm_pow]
    push_cast
    ring
  rw [planeDeriv_eq_complexMatrix h1, det_complexMatrix, ← complexMatrix_mul, h2]
  refine ⟨h0, pow_pos (norm_pos_iff.2 (pow_ne_zero 2 h0)) 2, ?_⟩
  simp only [complexMatrix, Matrix.trace_fin_two_of, Complex.ofReal_re]
  positivity

/-- **Two copies of a part over the plane are joined.**  In the coordinate of the union the points
of the copy `χ i` are given by the holomorphic map `φ i`. -/
theorem exists_planeJoin {O₀ : Bool → Opens ℂ} (h : IsPlaneLabelling F O)
    (h' : IsPlaneLabelling F' O') (hO : ∀ w, w ∈ O ↔ ∃ i, w ∈ O₀ i)
    (hOc : IsPreconnected {w | w ∈ O₀ false ∧ w ∈ O₀ true}) {X : Piece (Fin 2 → ℤˣ) pairTwist}
    {χ : Bool → K.planePiece h' → X} (hχ : ∀ i, Piece.IsPart (χ i)) {φ c : Bool → ℂ → ℂ}
    (hφ : ∀ i, MapsTo (φ i) (O₀ i) O') (hφi : ∀ i, InjOn (φ i) (O₀ i))
    (hφs : ∀ i, ContDiffOn ℝ ∞ (φ i) (O₀ i)) (hc : ∀ i, ContDiffOn ℝ ∞ (c i) (O₀ i))
    (hφc : ∀ i, ∀ w ∈ O₀ i, c i w ≠ 0 ∧ HasDerivAt (φ i) (c i w ^ 2) w)
    (hF : ∀ i j, IsSquareTimes (O₀ i) (F j) fun w => F' j (φ i w))
    (h₁ : ∀ w ∈ O₀ false, w ∈ O₀ true → ∀ x, (K.planeBase h' x).1 = φ false w →
      ∃ y, χ true y = χ false x ∧ K.planeBase h' y = (φ true w, (K.planeBase h' x).2))
    (h₂ : ∀ w ∈ O₀ false, ∀ w' ∈ O₀ true, ∀ x y, (K.planeBase h' x).1 = φ false w →
      (K.planeBase h' y).1 = φ true w' → χ true y = χ false x →
      w = w' ∧ (K.planeBase h' x).2 = (K.planeBase h' y).2) :
    ∃ σ : K.planePiece h → X, Piece.IsPart σ ∧ ∀ i, IsPlaneCopy σ (χ i) (φ i) (O₀ i) := by
  have h₀ : ∀ i, IsPlaneLabelling F (O₀ i) := fun i =>
    ⟨fun j => (h.contDiffOn j).mono fun w hw => (hO w).2 ⟨i, hw⟩,
      fun j w hw => h.ne_zero j w ((hO w).2 ⟨i, hw⟩)⟩
  choose m hm hms hmb using fun i =>
    exists_squareMap (K := K) (h₀ i) h' (hφ i) (hφi i) (hφs i) (hc i) (hφc i) (hF i)
  have h₃ : ∀ x y, K.planeBase (h₀ false) x = K.planeBase (h₀ true) y →
      ∃ g : Fin 2 → ℤˣ, χ false (m false x) = g • χ true (m true y) := fun x y hxy => by
    have h1 := planeBase_mem y
    rw [← hxy] at h1
    obtain ⟨z, hz, hzb⟩ := h₁ _ (planeBase_mem x) h1 _ (congrArg Prod.fst (hmb false x))
    have h2 : K.planeBase h' (m true y) = K.planeBase h' z := by
      rw [hzb, hmb, hmb, hxy]
    obtain ⟨g, hg⟩ := planeBase_eq_iff.1 h2
    exact ⟨g, by rw [← hz, ← hg, (hχ true).map_smul]⟩
  have h₄ : ∀ x y, χ false (m false x) = χ true (m true y) →
      K.planeBase (h₀ false) x = K.planeBase (h₀ true) y := fun x y hxy => by
    obtain ⟨h1, h2⟩ := h₂ _ (planeBase_mem x) _ (planeBase_mem y) _ _
      (congrArg Prod.fst (hmb false x)) (congrArg Prod.fst (hmb true y)) hxy.symm
    rw [hmb, hmb] at h2
    exact Prod.ext h1 h2
  obtain ⟨σ, hσ, -, hσι⟩ := exists_planeUnion h h₀ hO hOc (r := fun i x => χ i (m i x))
    (fun i => (hχ i).comp (hm i)) h₃ h₄
  refine ⟨σ, hσ, fun i U hU hUi => ?_⟩
  obtain ⟨ι, hι, hιs, hιb⟩ := hσι i hU hUi
  refine ⟨fun x => m i (ι x), (hm i).comp hι, (hms i).comp hιs (hm i) hι, fun x => ⟨?_, (hιb x).2⟩⟩
  rw [hmb, (hιb x).1]

end FurtherProofs.PropertyP.SurfaceNeck
