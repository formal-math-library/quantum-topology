/-
Ends next to two necks which are to be joined crosswise.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.HoledNecks
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.NeckLift
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.SubNeck

/-!
# Holes next to necks

Two necks are to be cut and joined crosswise.  Odd tori are removed in both necks, next to smaller
necks, and in a third neck of the piece with the new neck.  Then there are ends next to all halves
of the smaller necks.

## Main results

* `FurtherProofs.PropertyP.SurfaceNeck.IsJoint.exists_isCrossing`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP.SurfaceNeck

variable {K K' : SurfaceNeck} {X : TwistedSpace} {k k' : K.piece → X.toPiece}

/-- The place of a smaller neck. -/
theorem log_norm_plane_subNeck {σ : K.piece → K.piece} {j : ℝ}
    (hσ : ∀ x, K.base (σ x) = (subPlane j (K.plane x), (K.base x).2)) (x : K.piece) :
    Real.log ‖K.plane (σ x)‖ = (Real.log ‖K.plane x‖ + 2 * j) / 3 := by
  rw [← log_norm_subPlane (plane_ne_zero x), plane, hσ]

theorem norm_plane_lt_one_iff {x : K.piece} : ‖K.plane x‖ < 1 ↔ Real.log ‖K.plane x‖ < 0 :=
  (Real.log_neg_iff (norm_pos_iff.2 (plane_ne_zero x))).symm

theorem one_lt_norm_plane_iff {x : K.piece} : 1 < ‖K.plane x‖ ↔ 0 < Real.log ‖K.plane x‖ :=
  (Real.log_pos_iff (norm_nonneg _)).symm

theorem norm_plane_eq_one_iff {x : K.piece} : ‖K.plane x‖ = 1 ↔ Real.log ‖K.plane x‖ = 0 := by
  rw [← not_iff_not, ← ne_eq, ← ne_eq, ne_iff_lt_or_gt, ne_iff_lt_or_gt, norm_plane_lt_one_iff]
  exact or_congr_right one_lt_norm_plane_iff

variable {n : Counting} {Y : TwistedSpace} {L : List (Σ K : SurfaceNeck, K.piece → X.toPiece)}
  {e : Y.toPiece → X.toPiece}

/-- **A half of a neck with a hole has an end.** -/
theorem isOutlet_half (he : IsHoled n L e) (hk : K.IsIn X k) {S : Set ℝ} (hS : S.OrdConnected)
    (hSo : IsOpen S) {σ : K.piece → K.piece} (hσ : Piece.IsPart σ)
    (hσf : Piece.CarriesField σ (fun x => normalField K.normal (K.base x).2)
      fun x => normalField K.normal (K.base x).2)
    (hσS : ∀ x, ‖K.plane (σ x)‖ ∈ S) (hσL : ⟨K, k ∘ σ⟩ ∈ L)
    (hL : ∀ q ∈ L, q ≠ ⟨K, k ∘ σ⟩ → ∀ x, ‖K.plane x‖ ∈ S → k x ∉ range q.2) {M : Set Y.toPiece}
    (hM : ∀ y x, ‖K.plane x‖ ∈ S → k x = e y → y ∈ M) :
    Piece.IsOutlet Y.time M (e ⁻¹' (k '' {x | ‖K.plane x‖ ∈ S})) := by
  let C : Opens K.piece := ⟨{x | ‖K.plane x‖ ∈ S}, hSo.preimage contMDiff_plane.continuous.norm⟩
  have hC : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ C, g • x ∈ C := fun g x hx => by
    show ‖(K.base (g • x)).1‖ ∈ S
    rwa [base_smul]
  have hv := Piece.isEmbedding_val C hC
  have hvf := hv.carriesField (s := fun x : C => normalField K.normal (K.base x.1).2)
    (s' := fun x => normalField K.normal (K.base x).2) fun _ => rfl
  have h1 : range (k ∘ (Subtype.val : C → K.piece)) = k '' {x | ‖K.plane x‖ ∈ S} := by
    rw [range_comp, Subtype.range_coe]
    rfl
  rw [← h1]
  refine he.isOutlet (isConnected_restrict hS C hC fun _ => Iff.rfl) (hk.isPart.comp hv.isPart)
    (hk.carriesField.comp hvf hk.isPart hv.isPart) hσL (hσ.codRestrict hσf C hC hσS).1
    (fun _ => rfl) (fun q hq hqk => ?_) fun y => ?_
  · rw [disjoint_left]
    rintro _ ⟨x, rfl⟩
    exact hL q hq hqk _ (Subtype.prop (p := (· ∈ C)) x)
  · rintro ⟨x, hx⟩
    exact hM y _ (Subtype.prop (p := (· ∈ C)) x) hx

/-- **Ends are made next to the halves of two necks** which are to be joined crosswise. -/
theorem IsJoint.exists_isCrossing (hn : IsInvariant n) (hH : HasHoles n) (hX : X.IsConnected)
    (hk : K.IsIn X k) (hk' : K.IsIn X k') (hkk' : Disjoint (range k) (range k'))
    {W : Piece (Fin 2 → ℤˣ) pairTwist} {w : W → ℍ[ℝ]} {c : K.piece → W} {hc : Piece.IsPart c}
    {m : K.cut hc → X.toPiece} (hm : K.IsJoint k k' w hc m) (hcut : (K.cut hc).IsConnected)
    {c' : K'.piece → W} (hc' : Piece.IsPart c')
    (hcw' : Piece.CarriesField c' (fun x => normalField K'.normal (K'.base x).2) w)
    (hcc' : Disjoint (range c) (range c')) {σ : K.piece → K.piece} (hσ : Piece.IsPart σ)
    (hσf : Piece.CarriesField σ (fun x => normalField K.normal (K.base x).2)
      fun x => normalField K.normal (K.base x).2)
    (hσb : ∀ x, K.base (σ x) = (subPlane 0 (K.plane x), (K.base x).2))
    {c₁ : K.piece → K'.cut hc'} (hc₁ : Piece.IsPart c₁)
    (hcw₁ : Piece.CarriesField c₁ (fun x => normalField K.normal (K.base x).2)
      fun x : K'.outside hc' => w x.1)
    (hcc₁ : ∀ x, Subtype.val (p := (· ∈ K'.outside hc')) (c₁ x) = c (σ x)) :
    ∃ (L : List (Σ K : SurfaceNeck, K.piece → X.toPiece)) (Y : TwistedSpace)
      (e : Y.toPiece → X.toPiece) (k₁ k₁' : K.piece → Y.toPiece) (O : Fin 3 → Set Y.toPiece)
      (m₁ : K.cut hc₁ → Y.toPiece), Y.IsConnected ∧ IsHoled n L e ∧
      (∀ q ∈ L, range q.2 ⊆ range k ∪ range k' ∪ range m ∧ Disjoint (range (k ∘ σ)) (range q.2) ∧
        Disjoint (range (k' ∘ σ)) (range q.2)) ∧ K.IsIn Y k₁ ∧ K.IsIn Y k₁' ∧
      (∀ x, e (k₁ x) = k (σ x)) ∧ (∀ x, e (k₁' x) = k' (σ x)) ∧ K.IsCrossing k₁ k₁' O ∧
      K.IsJoint k₁ k₁' (fun x : K'.outside hc' => w x.1) hc₁ m₁ ∧ (∀ x, m₁ x ∈ O 0) ∧
      ∀ x, e (m₁ x) ∈ range m := by
  obtain ⟨σ₁, hσ₁, hσ₁f, hσ₁b⟩ := K.exists_subNeck (j := 1) (by simp)
  obtain ⟨σ₂, hσ₂, hσ₂f, hσ₂b⟩ := K.exists_subNeck (j := -1) (by simp)
  have s₀ := log_norm_plane_subNeck hσb
  have s₁ := log_norm_plane_subNeck hσ₁b
  have s₂ := log_norm_plane_subNeck hσ₂b
  have t₁ : ∀ x, 1 < ‖K.plane (σ₁ x)‖ := fun x => one_lt_norm_plane_iff.2 (by
    rw [s₁]
    linarith [(log_norm_plane_mem x).1])
  have t₂ : ∀ x, ‖K.plane (σ₂ x)‖ < 1 := fun x => norm_plane_lt_one_iff.2 (by
    rw [s₂]
    linarith [(log_norm_plane_mem x).2])
  have u₁ : ∀ x, ‖K.plane (σ x)‖ < 1 ↔ ‖K.plane x‖ < 1 := fun x => by
    rw [norm_plane_lt_one_iff, norm_plane_lt_one_iff, s₀]
    constructor <;> intro <;> linarith
  have u₂ : ∀ x, 1 < ‖K.plane (σ x)‖ ↔ 1 < ‖K.plane x‖ := fun x => by
    rw [one_lt_norm_plane_iff, one_lt_norm_plane_iff, s₀]
    constructor <;> intro <;> linarith
  have u₃ : ∀ x, ‖K.plane x‖ = 1 → ‖K.plane (σ x)‖ = 1 := fun x hx =>
    le_antisymm (not_lt.1 ((u₂ x).not.2 hx.not_gt)) (not_lt.1 ((u₁ x).not.2 hx.not_lt))
  have hcK : ∀ x, ‖K.plane x‖ ≠ 1 → c x ∈ K.outside hc := fun x hx =>
    fun ⟨y, hy, hyx⟩ => hx (hc.injective hyx ▸ hy)
  -- the third neck
  have hcK' : ∀ x, c' x ∈ K.outside hc := fun x ⟨y, _, hy⟩ => disjoint_range_iff.1 hcc' y x hy
  obtain ⟨hp', hf'⟩ := hc'.codRestrict hcw' (K.outside hc) (K.smul_mem_outside hc) hcK'
  obtain ⟨κ, hκ, hκm⟩ : ∃ κ : K'.piece → X.toPiece, K'.IsIn X κ ∧
      ∀ x, κ x = m ⟨c' x, hcK' x⟩ :=
    ⟨_, ⟨hm.isPart.comp hp', hm.carriesField.comp hf' hm.isPart hp'⟩, fun _ => rfl⟩
  have d₁ : ∀ x y, κ x ≠ k y := fun x y h => by
    rw [hκm] at h
    rcases lt_or_ge ‖K.plane y‖ 1 with hy | hy
    · exact disjoint_range_iff.1 hcc' y x (congrArg Subtype.val (hm.isPart.injective
        (h.trans (hm.apply_inner y (hcK y hy.ne) hy).symm))).symm
    · exact hm.left_notMem hy ⟨_, h⟩
  have d₂ : ∀ x y, κ x ≠ k' y := fun x y h => by
    rw [hκm] at h
    rcases le_or_gt ‖K.plane y‖ 1 with hy | hy
    · exact hm.right_notMem hy ⟨_, h⟩
    · exact disjoint_range_iff.1 hcc' y x (congrArg Subtype.val (hm.isPart.injective
        (h.trans (hm.apply_outer y (hcK y hy.ne') hy).symm))).symm
  have d₃ : ∀ x y, k x ≠ k' y := disjoint_range_iff.1 hkk'
  obtain ⟨L, hL₀⟩ : ∃ L : List (Σ K : SurfaceNeck, K.piece → X.toPiece),
      L = [⟨K', κ⟩, ⟨K, k ∘ σ₁⟩, ⟨K, k' ∘ σ₂⟩] := ⟨_, rfl⟩
  have hL₁ : ∀ {P : (Σ K : SurfaceNeck, K.piece → X.toPiece) → Prop},
      (∀ q ∈ L, P q) ↔ P ⟨K', κ⟩ ∧ P ⟨K, k ∘ σ₁⟩ ∧ P ⟨K, k' ∘ σ₂⟩ := by simp [hL₀]
  obtain ⟨Y, e, hY, he⟩ := hH.exists_isHoled hn hX (L := L)
    (hL₁.2 ⟨hκ, ⟨hk.isPart.comp hσ₁, hk.carriesField.comp hσ₁f hk.isPart hσ₁⟩,
      ⟨hk'.isPart.comp hσ₂, hk'.carriesField.comp hσ₂f hk'.isPart hσ₂⟩⟩) (by
      rw [hL₀]
      simp only [List.pairwise_cons, List.forall_mem_cons, disjoint_range_iff]
      exact ⟨⟨fun x y => d₁ x _, fun x y => d₂ x _, by simp⟩, ⟨fun x y => d₃ _ _, by simp⟩, by simp,
        .nil⟩)
  have hL : ∀ q ∈ L, range q.2 ⊆ range k ∪ range k' ∪ range m ∧
      Disjoint (range (k ∘ σ)) (range q.2) ∧ Disjoint (range (k' ∘ σ)) (range q.2) := by
    simp only [hL₁, disjoint_range_iff]
    refine ⟨⟨range_subset_iff.2 fun x => .inr ⟨_, (hκm x).symm⟩, fun x y => (d₁ y _).symm,
      fun x y => (d₂ y _).symm⟩, ⟨range_subset_iff.2 fun x => .inl (.inl ⟨_, rfl⟩), fun x y h => ?_,
        fun x y => (d₃ _ _).symm⟩, ⟨range_subset_iff.2 fun x => .inl (.inr ⟨_, rfl⟩),
          fun x y => d₃ _ _, fun x y h => ?_⟩⟩
    · have h1 := congrArg (fun z => Real.log ‖K.plane z‖) (hk.isPart.injective h)
      simp only [s₀, s₁] at h1
      linarith [(log_norm_plane_mem x).2, (log_norm_plane_mem y).1]
    · have h1 := congrArg (fun z => Real.log ‖K.plane z‖) (hk'.isPart.injective h)
      simp only [s₀, s₂] at h1
      linarith [(log_norm_plane_mem x).1, (log_norm_plane_mem y).2]
  have hLe : ∀ x, (∀ q ∈ L, x ∉ range q.2) → x ∈ range e := fun x hx =>
    (he.mem_or x).resolve_right fun ⟨q, hq, y, _, hy⟩ => hx q hq ⟨y, hy⟩
  obtain ⟨k₁, hk₁, hk₁p, hk₁f⟩ := he.isPart.exists_lift he.carriesField (hk.isPart.comp hσ)
    (hk.carriesField.comp hσf hk.isPart hσ) (range_subset_iff.2 fun x => hLe _ fun q hq =>
      disjoint_left.1 (hL q hq).2.1 ⟨x, rfl⟩)
  obtain ⟨k₁', hk₁', hk₁p', hk₁f'⟩ := he.isPart.exists_lift he.carriesField (hk'.isPart.comp hσ)
    (hk'.carriesField.comp hσf hk'.isPart hσ) (range_subset_iff.2 fun x => hLe _ fun q hq =>
      disjoint_left.1 (hL q hq).2.2 ⟨x, rfl⟩)
  -- the piece with the new neck
  have hmid : ∀ y, ‖K.plane y‖ = 1 → ∃ z, ‖K.plane z‖ = 1 ∧ σ z = y := fun y hy => by
    have h1 : subPlane 0 (K.plane y) = K.plane y := by
      have h2 : (K.plane y).re ^ 2 + (K.plane y).im ^ 2 = 1 := by
        rw [← Complex.normSq_add_mul_I, Complex.re_add_im, Complex.normSq_eq_norm_sq, hy, one_pow]
      simp [subPlane, h2]
    obtain ⟨g, hg⟩ := base_eq_iff.1 ((hσb y).trans (Prod.ext h1 rfl) : K.base (σ y) = K.base y)
    exact ⟨g • y, by rwa [plane, base_smul], (hσ.map_smul g y).trans hg⟩
  have hv₁ := Piece.isEmbedding_val (K'.outside hc') (K'.smul_mem_outside hc')
  have hv₂ := Piece.isEmbedding_val (X := K'.cut hc') (K.outside hc₁) (K.smul_mem_outside hc₁)
  have hvK : ∀ x : K.outside hc₁, Subtype.val (p := (· ∈ K'.outside hc')) x.1 ∈ K.outside hc :=
    fun x ⟨y, hy, hyx⟩ => by
      obtain ⟨z, hz, rfl⟩ := hmid y hy
      exact x.2 ⟨z, hz, Subtype.ext ((hcc₁ z).trans hyx)⟩
  obtain ⟨f₁, f₂⟩ := (hv₁.comp hv₂).isPart.codRestrict ((hv₁.comp hv₂).carriesField
    (s := fun x : K.outside hc₁ => w (Subtype.val (p := (· ∈ K'.outside hc')) x.1)) (s' := w)
      fun _ => rfl) (K.outside hc) (K.smul_mem_outside hc) hvK
  have hmL : ∀ q ∈ L, ∀ (x : K.outside hc₁) y, ‖q.1.plane y‖ = 1 → q.2 y ≠ m ⟨_, hvK x⟩ :=
    hL₁.2 ⟨fun x y hy h => Subtype.prop (p := (· ∈ K'.outside hc')) x.1 ⟨y, hy,
      congrArg Subtype.val (hm.isPart.injective ((hκm y).symm.trans h))⟩,
      fun x y _ h => hm.left_notMem (t₁ y).le ⟨_, h.symm⟩,
      fun x y _ h => hm.right_notMem (t₂ y).le ⟨_, h.symm⟩⟩
  obtain ⟨m₁, hm₁, hm₁p, hm₁f⟩ := he.isPart.exists_lift he.carriesField (hm.isPart.comp f₁)
    (hm.carriesField.comp f₂ hm.isPart f₁) (range_subset_iff.2 fun x =>
      (he.mem_or _).resolve_right fun ⟨q, hq, y, hy, hyx⟩ => hmL q hq x y hy hyx)
  refine ⟨L, Y, e, k₁, k₁', ![e ⁻¹' range m, e ⁻¹' (k '' {x | ‖K.plane x‖ ∈ Ioi 1}),
    e ⁻¹' (k' '' {x | ‖K.plane x‖ ∈ Iio 1})], m₁, hY, he, hL, ⟨hk₁p, hk₁f⟩, ⟨hk₁p', hk₁f'⟩, hk₁,
    hk₁', ⟨hk₁p, hk₁p', disjoint_range_iff.2 fun x y h => d₃ (σ x) (σ y)
      ((hk₁ x).symm.trans ((congrArg e h).trans (hk₁' y))), Fin.forall_fin_succ.2 ⟨?_,
        Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩, fun {x} hx => ?_, fun {x} hx => ?_,
          fun {x} hx => ⟨σ x, (u₂ x).2 hx, (hk₁ x).symm⟩, fun {x} hx =>
            ⟨σ x, (u₁ x).2 hx, (hk₁' x).symm⟩⟩, ⟨hm₁p, hm₁f, hcw₁, fun x h hx => ?_,
              fun x h hx => ?_, fun {x} hx => ?_, fun {x} hx => ?_⟩, fun x => ⟨_, (hm₁ x).symm⟩,
    fun x => ⟨_, (hm₁ x).symm⟩⟩
  · refine he.isOutlet hcut hm.isPart hm.carriesField (k := ⟨K', κ⟩) (hL₀ ▸ List.mem_cons_self) hp'
      (fun x => (hκm x).symm) (hL₁.2 ⟨fun h => absurd rfl h, fun _ => disjoint_range_iff.2
        fun x y h => hm.left_notMem (t₁ y).le ⟨x, h⟩, fun _ => disjoint_range_iff.2
          fun x y h => hm.right_notMem (t₂ y).le ⟨x, h⟩⟩) ?_
    rintro y ⟨v, hv⟩ z hz
    exact ⟨fun h => hm.left_notMem (u₃ z hz).ge ⟨v, hv.trans ((congrArg e h).symm.trans (hk₁ z))⟩,
      fun h => hm.right_notMem (u₃ z hz).le ⟨v, hv.trans ((congrArg e h).symm.trans (hk₁' z))⟩⟩
  · refine isOutlet_half he hk ordConnected_Ioi isOpen_Ioi hσ₁ hσ₁f t₁ (by simp [hL₀])
      (hL₁.2 ⟨fun _ x _ ⟨y, hy⟩ => d₁ y x hy, fun h => absurd rfl h, fun _ x _ ⟨y, hy⟩ =>
        d₃ x _ hy.symm⟩) fun y x hx hxy z hz => ⟨fun h => ?_, fun h =>
          d₃ x (σ z) (hxy.trans ((congrArg e h).symm.trans (hk₁' z)))⟩
    obtain rfl : σ z = x := hk.isPart.injective ((hk₁ z).symm.trans ((congrArg e h).trans hxy.symm))
    exact (u₃ z hz).not_gt hx
  · refine isOutlet_half he hk' ordConnected_Iio isOpen_Iio hσ₂ hσ₂f t₂ (by simp [hL₀])
      (hL₁.2 ⟨fun _ x _ ⟨y, hy⟩ => d₂ y x hy, fun _ x _ ⟨y, hy⟩ => d₃ _ x hy, fun h =>
        absurd rfl h⟩) fun y x hx hxy z hz => ⟨fun h =>
          d₃ (σ z) x ((hk₁ z).symm.trans ((congrArg e h).trans hxy.symm)), fun h => ?_⟩
    obtain rfl : σ z = x :=
      hk'.isPart.injective ((hk₁' z).symm.trans ((congrArg e h).trans hxy.symm))
    exact (u₃ z hz).not_lt hx
  · exact ⟨⟨c (σ x), hcK _ ((u₁ x).2 hx).ne⟩,
      (hm.apply_inner (σ x) _ ((u₁ x).2 hx)).trans (hk₁ x).symm⟩
  · exact ⟨⟨c (σ x), hcK _ ((u₂ x).2 hx).ne'⟩,
      (hm.apply_outer (σ x) _ ((u₂ x).2 hx)).trans (hk₁' x).symm⟩
  · refine he.isPart.injective ((hm₁ _).trans (Eq.trans ?_ (hk₁ x).symm))
    exact (congrArg m (Subtype.ext (hcc₁ x))).trans
      (hm.apply_inner (σ x) (hcK _ ((u₁ x).2 hx).ne) ((u₁ x).2 hx))
  · refine he.isPart.injective ((hm₁ _).trans (Eq.trans ?_ (hk₁' x).symm))
    exact (congrArg m (Subtype.ext (hcc₁ x))).trans
      (hm.apply_outer (σ x) (hcK _ ((u₂ x).2 hx).ne') ((u₂ x).2 hx))
  · exact fun ⟨y, hy⟩ => hm.left_notMem (not_lt.1 ((u₁ x).not.2 hx.not_gt))
      ⟨_, (hm₁ y).symm.trans ((congrArg e hy).trans (hk₁ x))⟩
  · exact fun ⟨y, hy⟩ => hm.right_notMem (not_lt.1 ((u₂ x).not.2 hx.not_gt))
      ⟨_, (hm₁ y).symm.trans ((congrArg e hy).trans (hk₁' x))⟩

end FurtherProofs.PropertyP.SurfaceNeck
