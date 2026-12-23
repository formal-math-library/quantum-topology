import Canon.Lemmas.Bordism.Higher.Looped.Tuples
import Canon.Lemmas.FurtherTheory.BordismLooping.FoldedDirections

/-!
# Folded tuples of bordisms

Tuples of bordisms cut along `d + k` directions that lie over no interval in the `k` new ones are
folded to tuples cut along `d` directions, held at height `0` in the new directions they come back,
and interpolation between the identity and this composite gives families of such tuples.

## Main definitions and results

* `FurtherTheory.AvoidsNew`: no point lies over an interval in one of the new directions.
* `FurtherTheory.isPBordTuple_atHeightZero`, `FurtherTheory.isPBordTuple_foldPoint`,
  `FurtherTheory.isPBordTuple_mixPoint`: the three kinds of image.
-/

open Bornology HigherBord
open scoped ContDiff

namespace FurtherTheory

variable {r n d k l m : ℕ}

/-- The directions from an old one on, without the new ones. -/
def subDir (k : ℕ) (j : Fin d) (a : {a : Fin (d + k) // j.addNat k ≤ a}) : {a : Fin d // j ≤ a} :=
  have h : (j : ℕ) + k ≤ a.1 := Fin.le_def.1 a.2
  ⟨a.1.subNat k (by omega), Fin.le_def.2 (by simp only [Fin.val_subNat]; omega)⟩

/-- The directions from an old one on are old. -/
theorem addNat_subDir (j : Fin d) (a : {a : Fin (d + k) // j.addNat k ≤ a}) :
    (subDir k j a).1.addNat k = a.1 :=
  Fin.addNat_subNat ((Nat.le_add_left k j).trans (Fin.le_def.1 a.2))

/-- Different directions stay different. -/
theorem subDir_injective (j : Fin d) : Function.Injective (subDir k j) := fun a b h =>
  Subtype.ext ((addNat_subDir j a).symm.trans ((congrArg (fun c => c.1.addNat k) h).trans
    (addNat_subDir j b)))

/-- No point lies over an interval in one of the new directions. -/
def AvoidsNew {K : Fin (d + k) → ℕ} (I : ∀ i, IntSimplex (K i) l)
    (X : Set (TotalInf (d + k) l)) : Prop :=
  ∀ x ∈ X, ∀ i : Fin (d + k), (i : ℕ) < k → ∀ j,
    ¬((I i).a j x.2.2 ≤ x.2.1 i ∧ x.2.1 i ≤ (I i).b j x.2.2)

/-- A point between the first and the last interval. -/
theorem between_of_avoidsNew {K : Fin (d + k) → ℕ} {I : ∀ i, IntSimplex (K i) l}
    {X : Set (TotalInf (d + k) l)} (hX : AvoidsNew I X) {x : TotalInf (d + k) l} (hx : x ∈ X)
    (hbox : x.2 ∈ boxFamily I) {i : Fin (d + k)} (hi : (i : ℕ) < k) :
    (I i).b 0 x.2.2 < x.2.1 i ∧ x.2.1 i < (I i).a (Fin.last (K i)) x.2.2 :=
  ⟨not_le.1 fun h => hX x hx i hi 0 ⟨(hbox i).1.le, h⟩,
    not_le.1 fun h => hX x hx i hi (Fin.last (K i)) ⟨h, (hbox i).2.le⟩⟩

/-- A tuple without points over open intervals in the new directions has none over closed ones. -/
theorem avoidsNew_of_isPBordTuple {K : Fin (d + k) → ℕ} {I : ∀ i, IntSimplex (K i) l}
    {M : Fin m → Set (TotalInf (d + k) l)} (h : IsPBordTuple n I M)
    (hopen : ∀ i : Fin (d + k), (i : ℕ) < k → ∀ j β, ∀ x ∈ M β,
      ¬((I i).a j x.2.2 < x.2.1 i ∧ x.2.1 i < (I i).b j x.2.2)) (β : Fin m) :
    AvoidsNew I (M β) := by
  intro x hx i hi j hj
  obtain ⟨⟨r, hr⟩, -⟩ := h
  obtain ⟨σ, hI, hM⟩ := hr β
  obtain ⟨y, hy, rfl⟩ := hM.symm.subset hx
  obtain ⟨z, hz, hzs, hza, hzb⟩ := σ.exists_strictly_between i j hy
    (by rw [hI]; exact hj.1) (by rw [hI]; exact hj.2)
  rw [hI, ← hzs] at hza hzb
  exact hopen i hi j β (Total.toInf z) (hM.subset (Set.mem_image_of_mem _ hz)) ⟨hza, hzb⟩

/-- The points of the boxes whose old coordinates and parameter come from a compact set and that lie
between the first and the last interval in the new directions form a compact set. -/
theorem exists_isCompact_of_old {K : Fin (d + k) → ℕ} (I : ∀ i, IntSimplex (K i) l)
    {C : Set ((Fin d → ℝ) × ExtSimplex l)} (hC : ∀ q ∈ C, ∀ j : Fin d,
      (I (j.addNat k)).a 0 q.2 < q.1 j ∧ q.1 j < (I (j.addNat k)).b (Fin.last _) q.2)
    (hCc : IsCompact C) :
    ∃ C₀ ⊆ boxFamily I, IsCompact C₀ ∧ ∀ q : (Fin (d + k) → ℝ) × ExtSimplex l,
      ((fun j => q.1 (j.addNat k), q.2) : (Fin d → ℝ) × ExtSimplex l) ∈ C →
      (∀ i : Fin (d + k), (i : ℕ) < k →
        (I i).b 0 q.2 ≤ q.1 i ∧ q.1 i ≤ (I i).a (Fin.last (K i)) q.2) → q ∈ C₀ := by
  refine ⟨{q | ((fun j => q.1 (j.addNat k), q.2) : (Fin d → ℝ) × ExtSimplex l) ∈ C ∧
    ∀ i : Fin (d + k), (i : ℕ) < k →
      (I i).b 0 q.2 ≤ q.1 i ∧ q.1 i ≤ (I i).a (Fin.last (K i)) q.2}, ?_, ?_,
    fun q h h' => ⟨h, h'⟩⟩
  · rintro q ⟨hq, hq'⟩ i
    by_cases hi : (i : ℕ) < k
    · obtain ⟨h1, h2⟩ := hq' i hi
      exact ⟨((I i).lt 0 q.2).trans_le h1, h2.trans_lt ((I i).lt _ q.2)⟩
    · obtain ⟨j, rfl⟩ := exists_eq_addNat hi
      exact hC _ hq j
  · have hm : ∀ i, ∃ m, ∀ q ∈ C, m ≤ (I i).b 0 q.2 := fun i => by
      obtain ⟨m, hm⟩ := hCc.bddBelow_image (((I i).continuous_b 0).comp continuous_snd).continuousOn
      exact ⟨m, fun q hq => hm ⟨q, hq, rfl⟩⟩
    have hM : ∀ i, ∃ M, ∀ q ∈ C, (I i).a (Fin.last _) q.2 ≤ M := fun i => by
      obtain ⟨M, hM⟩ := hCc.bddAbove_image (((I i).continuous_a _).comp continuous_snd).continuousOn
      exact ⟨M, fun q hq => hM ⟨q, hq, rfl⟩⟩
    choose m hm using hm
    choose M hM using hM
    let φ : ((Fin d → ℝ) × ExtSimplex l) × (Fin (d + k) → ℝ) →
        (Fin (d + k) → ℝ) × ExtSimplex l := fun p =>
      (fun i => if h : k ≤ (i : ℕ) then p.1.1 (i.subNat k h) else p.2 i, p.1.2)
    have hφ : Continuous φ := by
      refine (continuous_pi fun i => ?_).prodMk (continuous_snd.comp continuous_fst)
      split_ifs with h
      · exact (continuous_apply _).comp (continuous_fst.comp continuous_fst)
      · exact (continuous_apply i).comp continuous_snd
    refine ((hCc.prod (isCompact_univ_pi fun i => isCompact_uIcc (a := m i) (b := M i))).image
      hφ).of_isClosed_subset ?_ ?_
    · refine (hCc.isClosed.preimage ((continuous_pi fun j => (continuous_apply _).comp
        continuous_fst).prodMk continuous_snd)).inter ?_
      show IsClosed {q : (Fin (d + k) → ℝ) × ExtSimplex l | ∀ i : Fin (d + k), (i : ℕ) < k →
        (I i).b 0 q.2 ≤ q.1 i ∧ q.1 i ≤ (I i).a (Fin.last (K i)) q.2}
      simp only [Set.ofPred_forall, Set.ofPred_and]
      refine isClosed_iInter fun i => isClosed_iInter fun _ => ?_
      exact (isClosed_le (((I i).continuous_b 0).comp continuous_snd)
        ((continuous_apply i).comp continuous_fst)).inter
          (isClosed_le ((continuous_apply i).comp continuous_fst)
            (((I i).continuous_a _).comp continuous_snd))
    · rintro q ⟨hq, hq'⟩
      refine ⟨(((fun j => q.1 (j.addNat k)), q.2), fun i => if (i : ℕ) < k then q.1 i else m i),
        ⟨hq, fun i _ => ?_⟩, Prod.ext (funext fun i => ?_) rfl⟩
      · by_cases hi : (i : ℕ) < k
        · simp only [if_pos hi]
          exact Set.Icc_subset_uIcc ⟨(hm i _ hq).trans (hq' i hi).1, (hq' i hi).2.trans (hM i _ hq)⟩
        · simp only [if_neg hi]
          exact Set.left_mem_uIcc
      · by_cases hi : (i : ℕ) < k
        · exact (dif_neg (not_le.2 hi)).trans (if_pos hi)
        · exact (dif_pos (not_lt.1 hi)).trans (congrArg q.1 (Fin.addNat_subNat (not_lt.1 hi)))

/-- A tuple cut along `d` directions, held at height `0` between the intervals of the new
directions. -/
theorem isPBordTuple_atHeightZero {K : Fin d → ℕ} {I : ∀ i, IntSimplex (K i) l}
    {M : Fin m → Set (TotalInf d l)} (h : IsPBordTuple n I M) {K' : Fin (d + k) → ℕ}
    {I' : ∀ i, IntSimplex (K' i) l} (hK : ∀ j : Fin d, K' (j.addNat k) = K j)
    (hold : ∀ j : Fin d, I' (j.addNat k) = (I j).reindex (castHom (hK j)))
    (hbox : ∀ i : Fin (d + k), (i : ℕ) < k → ∀ s,
      (I' i).a 0 s < 0 ∧ 0 < (I' i).b (Fin.last (K' i)) s)
    (havoid : ∀ i : Fin (d + k), (i : ℕ) < k → ∀ j s,
      ¬((I' i).a j s ≤ 0 ∧ 0 ≤ (I' i).b j s)) :
    IsPBordTuple n I' fun β => atHeightZero k '' M β := by
  refine h.image atHeightZero_injective id fun r β σ hI hM => ?_
  let L : (Fin (l + 1) → ℝ) → ((Fin r → ℝ) × (Fin d → ℝ)) →L[ℝ] (Fin r → ℝ) × (Fin (d + k) → ℝ) :=
    fun _ => heightLinear r d k
  have happ : ∀ x, Total.toInf (Total.applyFamily L x) = atHeightZero k x.toInf :=
    toInf_heightLinear
  have holdApp : ∀ (x : Total r d l) (j : Fin d),
      (Total.applyFamily L x).2.1 (j.addNat k) = x.2.1 j := fun x j =>
    (congrArg (fun y => y.2.1 (j.addNat k)) (happ x)).trans (atHeightZero_addNat x.toInf j)
  have hnewApp : ∀ (x : Total r d l) (i : Fin (d + k)), (i : ℕ) < k →
      (Total.applyFamily L x).2.1 i = 0 := fun x i hi =>
    (congrArg (fun y => y.2.1 i) (happ x)).trans (atHeightZero_of_lt x.toInf hi)
  refine (σ.exists_image_family I' (L := L) contDiff_const
    (fun _ => heightLinear_injective r d k)
    (fun x hx i => ?_) ?_ (fun C hC hCc => ?_) (fun i' j' x hx h1 h2 => ?_)).imp
    fun τ hτ => ⟨hτ.1, ?_⟩
  · show (I' i).a 0 x.2.2 < (Total.applyFamily L x).2.1 i ∧
      (Total.applyFamily L x).2.1 i < (I' i).b _ x.2.2
    by_cases hi : (i : ℕ) < k
    · rw [hnewApp x i hi]
      exact hbox i hi x.2.2
    · obtain ⟨j, rfl⟩ := exists_eq_addNat hi
      rw [holdApp, hold, IntSimplex.reindex_a, IntSimplex.reindex_b, castHom_zero, castHom_last,
        ← hI]
      exact σ.subset_box x hx j
  · convert σ.isBounded using 1
    rw [Set.image_image]
    rfl
  · refine ⟨(fun q : (Fin (d + k) → ℝ) × ExtSimplex l =>
        ((fun j => q.1 (j.addNat k) : Fin d → ℝ), q.2)) '' C, ?_,
      hCc.image ((continuous_pi fun j => (continuous_apply (j.addNat k)).comp
        continuous_fst).prodMk continuous_snd), fun x _ hxC => ⟨_, hxC, ?_⟩⟩
    · rintro _ ⟨q, hq, rfl⟩ j
      have hb := hC hq (j.addNat k)
      rw [hold, IntSimplex.reindex_a, IntSimplex.reindex_b, castHom_zero, castHom_last] at hb
      rw [hI]
      exact hb
    · exact Prod.ext (funext fun j => holdApp x j) rfl
  · by_cases hi : (i' : ℕ) < k
    · rw [hnewApp x i' hi] at h1 h2
      exact absurd ⟨h1, h2⟩ (havoid i' hi j' x.2.2)
    · obtain ⟨j, rfl⟩ := exists_eq_addNat hi
      refine ⟨j, subDir k j, subDir_injective j, fun s z a => ?_, castHom (hK j) j', ?_⟩
      · show (heightLinear r d k z).2 a.1 = z.2 (subDir k j a).1
        rw [← addNat_subDir j a]
        exact heightLinear_addNat z _
      · rw [holdApp, hold, ← hI] at h1 h2
        exact ⟨h1, h2⟩
  · rw [hτ.2, ← hM, Set.image_image, Set.image_image]
    simp only [happ]

/-- A tuple that lies over no interval in the new directions, folded. -/
theorem isPBordTuple_foldPoint {K : Fin (d + k) → ℕ} {I : ∀ i, IntSimplex (K i) l}
    {M : Fin m → Set (TotalInf (d + k) l)} (h : IsPBordTuple n I M)
    (hM : ∀ β, AvoidsNew I (M β)) {K' : Fin d → ℕ} {I' : ∀ i, IntSimplex (K' i) l}
    (hK : ∀ j : Fin d, K' j = K (j.addNat k))
    (hI' : ∀ j : Fin d, I' j = (I (j.addNat k)).reindex (castHom (hK j))) :
    IsPBordTuple n I' fun β => foldPoint (fun a => (I (newDir d a)).weight) '' M β := by
  choose W hW hW0 hWeq using fun a : Fin k => (I (newDir d a)).exists_contDiff_weight
  have hWe : (fun a => (I (newDir d a)).weight) = fun (a : Fin k) (s : ExtSimplex l) => W a s.1 :=
    funext fun a => (hWeq a).symm
  refine h.image (foldPoint_injective fun a s => ((I (newDir d a)).weight_pos s).ne')
    (fun r => k + r) fun r β σ hI hσM => ?_
  let L := foldLinear r d W
  have happ : ∀ x, Total.toInf (Total.applyFamily L x) =
      foldPoint (fun a => (I (newDir d a)).weight) x.toInf := fun x => by
    rw [hWe]
    exact toInf_foldLinear W x
  have hmem : ∀ x ∈ σ.M, Total.toInf x ∈ M β ∧ x.2 ∈ boxFamily I := fun x hx =>
    ⟨hσM.subset (Set.mem_image_of_mem _ hx), hI ▸ σ.subset_box x hx⟩
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 σ.isBounded
  refine (σ.exists_image_family I' (L := L) (contDiff_foldLinear hW)
    (fun S => foldLinear_injective fun a => hW0 a S)
    (fun x hx j => ?_) (isBounded_iff_forall_norm_le.2 ⟨1 + |C|, ?_⟩) (fun C' hC' hCc => ?_)
    (fun i' j' x hx h1 h2 => ?_)).imp
    fun τ hτ => ⟨hτ.1, ?_⟩
  · show (I' j).a 0 x.2.2 < x.2.1 (j.addNat k) ∧ x.2.1 (j.addNat k) < (I' j).b _ x.2.2
    rw [hI', IntSimplex.reindex_a, IntSimplex.reindex_b, castHom_zero, castHom_last]
    exact (hmem x hx).2 (j.addNat k)
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => ?_
    have hv := congrFun (congrArg (fun y : TotalInf d l => y.1) (happ x)) (a : ℕ)
    simp only [Total.toInf, extendZero, dif_pos a.isLt, Fin.eta, foldPoint] at hv
    rw [Real.norm_eq_abs, hv]
    unfold foldVec
    split_ifs with hak
    · exact (IntSimplex.abs_weight_mul_le _ ((hmem x hx).2 _).1 ((hmem x hx).2 _).2).trans
        (le_add_of_nonneg_right (abs_nonneg C))
    · exact ((abs_extendZero_le x.1 _).trans ((hC x.1 ⟨x, hx, rfl⟩).trans (le_abs_self C))).trans
        (le_add_of_nonneg_left zero_le_one)
  · obtain ⟨C₀, hC₀, hC₀c, hC₀m⟩ := exists_isCompact_of_old I (fun q hq j => by
      have hb := hC' hq j
      rw [hI', IntSimplex.reindex_a, IntSimplex.reindex_b, castHom_zero, castHom_last] at hb
      exact hb) hCc
    refine ⟨C₀, hI ▸ hC₀, hC₀c, fun x hx hxC => hC₀m x.2 hxC fun i hi => ?_⟩
    obtain ⟨hb, ha⟩ := between_of_avoidsNew (hM β) (hmem x hx).1 (hmem x hx).2 hi
    exact ⟨hb.le, ha.le⟩
  · refine ⟨i'.addNat k, fun a => ⟨a.1.addNat k, Fin.le_def.2 (by
      have := Fin.le_def.1 a.2
      simpa using this)⟩, fun a b h => Subtype.ext ((Fin.addNat_inj k).1 (congrArg Subtype.val h)),
      fun s z a => rfl, castHom (hK i') j', ?_⟩
    change (I' i').a j' x.2.2 ≤ x.2.1 (i'.addNat k) at h1
    change x.2.1 (i'.addNat k) ≤ (I' i').b j' x.2.2 at h2
    rw [hI', ← hI] at h1 h2
    exact ⟨h1, h2⟩
  · rw [hτ.2, ← hσM, Set.image_image, Set.image_image]
    simp only [happ]

/-- A tuple that lies over no interval in the new directions, interpolated with its folded copy at
height `0`, the intervals being moved towards those on either side of `0`. -/
theorem isPBordTuple_mixPoint {K : Fin (d + k) → ℕ} {I : ∀ i, IntSimplex (K i) l}
    {M : Fin m → Set (TotalInf (d + k) l)} (h : IsPBordTuple n I M)
    (hK : ∀ i : Fin (d + k), (i : ℕ) < k → K i = 1)
    (hM : ∀ β, AvoidsNew I (M β)) (c : Fin (l + 1) → ℝ) :
    IsPBordTuple n
      (fun i => if (i : ℕ) < k then IntSimplex.conv c (I i) (IntSimplex.gap (K i) l) else I i)
      fun β => mixPoint (fun s => Real.smoothTransition (ExtSimplex.affine c s))
        (fun a => (I (newDir d a)).weight) '' M β := by
  choose W hW hW0 hWeq using fun a : Fin k => (I (newDir d a)).exists_contDiff_weight
  have hWe : (fun a => (I (newDir d a)).weight) = fun (a : Fin k) (s : ExtSimplex l) => W a s.1 :=
    funext fun a => (hWeq a).symm
  let I' : ∀ i, IntSimplex (K i) l := fun i =>
    if (i : ℕ) < k then IntSimplex.conv c (I i) (IntSimplex.gap (K i) l) else I i
  have hI'new : ∀ i : Fin (d + k), (i : ℕ) < k →
      I' i = IntSimplex.conv c (I i) (IntSimplex.gap (K i) l) := fun i hi => if_pos hi
  have hI'old : ∀ i : Fin (d + k), ¬(i : ℕ) < k → I' i = I i := fun i hi => if_neg hi
  let μ : (Fin (l + 1) → ℝ) → ℝ := fun y => Real.smoothTransition (∑ a, y a * c a)
  have hμ : ContDiff ℝ ∞ μ := Real.smoothTransition.contDiff.comp
    (ContDiff.sum fun a _ => (contDiff_apply ℝ ℝ a).mul contDiff_const)
  have h0 : ∀ y, 0 ≤ μ y := fun _ => Real.smoothTransition.nonneg _
  have h1 : ∀ y, μ y ≤ 1 := fun _ => Real.smoothTransition.le_one _
  refine h.image (mixPoint_injective _ fun a s => ((I (newDir d a)).weight_pos s).ne')
    (fun r => k + r) fun r β σ hI hσM => ?_
  let L := mixLinear r d μ W
  have happ : ∀ x, Total.toInf (Total.applyFamily L x) =
      mixPoint (fun s => Real.smoothTransition (ExtSimplex.affine c s))
        (fun a => (I (newDir d a)).weight) x.toInf := fun x => by
    rw [hWe]
    exact toInf_mixLinear μ W x
  have happ2 : ∀ (x : Total r (d + k) l) (i : Fin (d + k)), (Total.applyFamily L x).2.1 i =
      if (i : ℕ) < k then (1 - μ x.2.2.1) * x.2.1 i else x.2.1 i := fun x i =>
    congrFun (congrArg (fun y : TotalInf (d + k) l => y.2.1) (happ x)) i
  have holdApp : ∀ (x : Total r (d + k) l) (i : Fin (d + k)), ¬(i : ℕ) < k →
      (Total.applyFamily L x).2.1 i = x.2.1 i := fun x i hi => (happ2 x i).trans (if_neg hi)
  have hmem : ∀ x ∈ σ.M, Total.toInf x ∈ M β ∧ x.2 ∈ boxFamily I := fun x hx =>
    ⟨hσM.subset (Set.mem_image_of_mem _ hx), hI ▸ σ.subset_box x hx⟩
  have hbetween : ∀ x ∈ σ.M, ∀ i : Fin (d + k), (i : ℕ) < k →
      (I i).b 0 x.2.2 < x.2.1 i ∧ x.2.1 i < (I i).a (Fin.last (K i)) x.2.2 := fun x hx i hi =>
    between_of_avoidsNew (hM β) (hmem x hx).1 (hmem x hx).2 hi
  have hne : ∀ i : Fin (d + k), (i : ℕ) < k → Fin.last (K i) ≠ 0 := fun i hi he => by
    have := congrArg Fin.val he
    simp [hK i hi] at this
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 σ.isBounded
  refine (σ.exists_image_family I' (L := L) (contDiff_mixLinear hμ hW)
    (fun S => mixLinear_injective μ fun a => hW0 a S)
    (fun x hx i => ?_) (isBounded_iff_forall_norm_le.2 ⟨1 + |C|, ?_⟩) (fun C' hC' hCc => ?_)
    (fun i' j' x hx e1 e2 => ?_)).imp fun τ hτ => ⟨hτ.1, ?_⟩
  · show (I' i).a 0 x.2.2 < (Total.applyFamily L x).2.1 i ∧
      (Total.applyFamily L x).2.1 i < (I' i).b _ x.2.2
    by_cases hi : (i : ℕ) < k
    · rw [happ2, if_pos hi, hI'new i hi]
      obtain ⟨hb, ha⟩ := (hmem x hx).2 i
      have hg : ((IntSimplex.gap (K i) l).a 0 x.2.2 < 0) ∧
          0 < (IntSimplex.gap (K i) l).b (Fin.last (K i)) x.2.2 := by
        simp [IntSimplex.gap, hne i hi]
      exact ⟨(IsPBordTuple.lt_of_convex (h0 _) (h1 _) hb hg.1).trans_le
          (le_of_eq (by rw [mul_zero, add_zero])),
        lt_of_le_of_lt (le_of_eq (by rw [mul_zero, add_zero]; rfl))
            (IsPBordTuple.lt_of_convex (h0 _) (h1 _) ha hg.2)⟩
    · rw [holdApp x i hi, hI'old i hi]
      exact (hmem x hx).2 i
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => ?_
    have hv := congrFun (congrArg (fun y : TotalInf (d + k) l => y.1) (happ x)) (a : ℕ)
    simp only [Total.toInf, extendZero, dif_pos a.isLt, Fin.eta, mixPoint] at hv
    rw [Real.norm_eq_abs, hv]
    have hx1 : ∀ b, |extendZero r x.1 b| ≤ 1 + |C| := fun b =>
      ((abs_extendZero_le x.1 b).trans ((hC x.1 ⟨x, hx, rfl⟩).trans (le_abs_self C))).trans
        (le_add_of_nonneg_left zero_le_one)
    have hx2 : |(foldPoint (fun b => (I (newDir d b)).weight) x.toInf).1 (a : ℕ)| ≤ 1 + |C| := by
      simp only [foldPoint, foldVec]
      split_ifs with hak
      · exact (IntSimplex.abs_weight_mul_le _ ((hmem x hx).2 _).1 ((hmem x hx).2 _).2).trans
          (le_add_of_nonneg_right (abs_nonneg C))
      · exact hx1 _
    obtain ⟨p1, p2⟩ := abs_le.1 (hx1 (a : ℕ))
    obtain ⟨q1, q2⟩ := abs_le.1 hx2
    have m0 : 0 ≤ μ x.2.2.1 := h0 _
    have m1 : μ x.2.2.1 ≤ 1 := h1 _
    change |(1 - μ x.2.2.1) * extendZero r x.1 (a : ℕ) + μ x.2.2.1 *
      (foldPoint (fun b => (I (newDir d b)).weight) x.toInf).1 (a : ℕ)| ≤ _
    exact abs_le.2
      ⟨by nlinarith [mul_le_mul_of_nonneg_left p1 (sub_nonneg.2 m1),
          mul_le_mul_of_nonneg_left q1 m0],
        by nlinarith [mul_le_mul_of_nonneg_left p2 (sub_nonneg.2 m1),
          mul_le_mul_of_nonneg_left q2 m0]⟩
  · obtain ⟨C₀, hC₀, hC₀c, hC₀m⟩ := exists_isCompact_of_old I
      (C := (fun q : (Fin (d + k) → ℝ) × ExtSimplex l =>
        ((fun j => q.1 (j.addNat k) : Fin d → ℝ), q.2)) '' C') (by
        rintro _ ⟨q, hq, rfl⟩ j
        have hb := hC' hq (j.addNat k)
        rw [hI'old _ (addNat_not_lt k j)] at hb
        exact hb)
      (hCc.image ((continuous_pi fun j => (continuous_apply (j.addNat k)).comp
        continuous_fst).prodMk continuous_snd))
    exact ⟨C₀, hI ▸ hC₀, hC₀c, fun x hx hxC => hC₀m x.2
      ⟨_, hxC, Prod.ext (funext fun j => holdApp x _ (addNat_not_lt k j)) rfl⟩ fun i hi =>
        ⟨(hbetween x hx i hi).1.le, (hbetween x hx i hi).2.le⟩⟩
  · by_cases hi : (i' : ℕ) < k
    · rw [happ2, if_pos hi, hI'new i' hi] at e1 e2
      exact absurd ⟨e1, e2⟩
        (IsPBordTuple.not_mem_conv_gap c (hK i' hi) (hbetween x hx i' hi) j')
    · refine ⟨i', id, Function.injective_id, fun s z a => ?_, j', ?_⟩
      · have ha : ¬(a.1 : ℕ) < k := fun h => hi (lt_of_le_of_lt (Fin.le_def.1 a.2) h)
        simp [L, mixLinear, ha]
      · rw [holdApp x i' hi, hI'old i' hi, ← hI] at e1 e2
        exact ⟨e1, e2⟩
  · rw [hτ.2, ← hσM, Set.image_image, Set.image_image]
    simp only [happ]

end FurtherTheory
