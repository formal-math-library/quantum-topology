import Canon.Lemmas.Bordism.Higher.Reparametrize
import Canon.Lemmas.FurtherTheory.BordismLooping.FoldedFamilies
import Canon.Lemmas.FurtherTheory.BordismLooping.LineChart

/-!
# Coordinates as directions

The first `k` coordinates of a point of `ℝ^∞ × ℝ^d` are read as coordinates in `k` new directions,
in the open intervals that given intervals span there. This identifies `ℝ^∞ × ℝ^d` with the product
of `ℝ^∞ × ℝ^d` and these open intervals. So bordisms cut along `d + k` directions that lie over no
interval in the new ones become bordisms cut along the `d` old ones.

## Main definitions and results

* `FurtherTheory.splitPoint I`: the map of points.
* `FurtherTheory.isPBordTuple_splitPoint`: the preimage of a tuple of bordisms.
-/

open Bornology HigherBord
open scoped ContDiff

noncomputable section

namespace FurtherTheory

/-- Submersivity passes to the preimage under a smooth map between spaces of one dimension whose
derivative at the point is injective and lies over an injective map `q` of the bases. -/
theorem isSubmersiveOnAt_preimage {E E' G G' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [AddCommGroup G] [Module ℝ G] [AddCommGroup G'] [Module ℝ G'] {m : ℕ} {M : Set E} {Φ : E' → E}
    (hΦ : ContDiff ℝ ∞ Φ) {x : E'} {p : E →ₗ[ℝ] G} {T : Submodule ℝ G} {p' : E' →ₗ[ℝ] G'}
    {T' : Submodule ℝ G'} (hE : Module.finrank ℝ E' = Module.finrank ℝ E)
    (hi : Function.Injective (fderiv ℝ Φ x)) {q : G' → G} (hq : Function.Injective q)
    (hT : ∀ w, q w ∈ T ↔ w ∈ T') (hp : ∀ e, p (fderiv ℝ Φ x e) = q (p' e))
    (h : IsSubmersiveOnAt m M p T (Φ x)) : IsSubmersiveOnAt m (Φ ⁻¹' M) p' T' x := by
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hE).1 hi
  refine h.preimage_contDiff hΦ (by rw [hE]) (fun K _ y => ?_) (fun K hK w hw => ?_) fun e he =>
    (hT _).1 (hp e ▸ he)
  · obtain ⟨e, he⟩ := hs y
    exact ⟨e, 0, K.zero_mem, by rw [add_zero]; exact he.symm⟩
  · obtain ⟨e, he, hpe⟩ := hK (q w) ((hT w).2 hw)
    obtain ⟨e', rfl⟩ := hs e
    exact ⟨e', he, hq ((hp e').symm.trans hpe)⟩

variable {r n d k l m : ℕ} {K : Fin (d + k) → ℕ}

/-- A point of `ℝ^∞ × ℝ^d` as a point of `ℝ^∞ × ℝ^(d+k)`: its first `k` coordinates in `ℝ^∞`, in
reverse order, become its coordinates in `k` first directions, in the open intervals that `I` spans
there. -/
def splitPoint (I : ∀ i, IntSimplex (K i) l) (x : TotalInf d l) : TotalInf (d + k) l :=
  (fun a => x.1 (a + k), fun i => if h : k ≤ (i : ℕ) then x.2.1 (i.subNat k h)
    else ofLine (I i) x.2.2 (x.1 (k - (i + 1))), x.2.2)

section Points

variable {I : ∀ i, IntSimplex (K i) l}

/-- The old coordinates of a split point. -/
theorem splitPoint_addNat (x : TotalInf d l) (j : Fin d) :
    (splitPoint I x).2.1 (j.addNat k) = x.2.1 j :=
  (dif_pos (not_lt.1 (addNat_not_lt k j))).trans (congrArg x.2.1 (Fin.ext (by simp)))

/-- The new coordinates of a split point. -/
theorem splitPoint_of_lt (x : TotalInf d l) {i : Fin (d + k)} (h : (i : ℕ) < k) :
    (splitPoint I x).2.1 i = ofLine (I i) x.2.2 (x.1 (k - (i + 1))) :=
  dif_neg (not_le.2 h)

/-- A split point lies in the box if the point does in the old directions. -/
theorem splitPoint_mem_boxFamily_iff {K' : Fin d → ℕ} {I' : ∀ i, IntSimplex (K' i) l}
    (h : ∀ j s, (I' j).a 0 s = (I (j.addNat k)).a 0 s ∧
      (I' j).b (Fin.last _) s = (I (j.addNat k)).b (Fin.last _) s) (x : TotalInf d l) :
    (splitPoint I x).2 ∈ boxFamily I ↔ x.2 ∈ boxFamily I' := by
  refine ⟨fun hb j => ?_, fun hb i => ?_⟩
  · have hj := hb (j.addNat k)
    rw [splitPoint_addNat] at hj
    rwa [(h j _).1, (h j _).2]
  · by_cases hi : (i : ℕ) < k
    · rw [splitPoint_of_lt x hi]
      exact (range_ofLine _ _).subset ⟨_, rfl⟩
    · obtain ⟨j, rfl⟩ := exists_eq_addNat hi
      have hj := hb j
      rw [(h j _).1, (h j _).2] at hj
      rwa [splitPoint_addNat]

/-- Selecting intervals changes no split point if the first and the last interval stay in the new
directions. -/
theorem splitPoint_reindex {K' : Fin (d + k) → ℕ} (g : ∀ i, Fin (K' i + 1) →o Fin (K i + 1))
    (hg : ∀ i : Fin (d + k), (i : ℕ) < k → g i 0 = 0 ∧ g i (Fin.last _) = Fin.last _) :
    splitPoint (fun i => (I i).reindex (g i)) = splitPoint I := by
  funext x
  refine Prod.ext rfl (Prod.ext (funext fun i => dite_congr rfl (fun _ => rfl) fun hi => ?_) rfl)
  obtain ⟨h0, h1⟩ := hg i (not_le.1 hi)
  simp only [ofLine, steepness, IntSimplex.reindex_a, IntSimplex.reindex_b, h0, h1]

variable (I) in
/-- A point is determined by its split point. -/
theorem splitPoint_injective : Function.Injective (splitPoint I) := by
  intro x y h
  have hs : x.2.2 = y.2.2 := congrArg (fun z : TotalInf (d + k) l => z.2.2) h
  have ht : ∀ i, (splitPoint I x).2.1 i = (splitPoint I y).2.1 i :=
    congrFun (congrArg (fun z : TotalInf (d + k) l => z.2.1) h)
  refine Prod.ext (funext fun a => ?_) (Prod.ext (funext fun j => ?_) hs)
  · by_cases ha : a < k
    · have e := ht (newDir d (Fin.rev ⟨a, ha⟩))
      have hr : k - ((newDir d (Fin.rev ⟨a, ha⟩) : ℕ) + 1) = a := by simp; omega
      rw [splitPoint_of_lt x (Fin.rev ⟨a, ha⟩).isLt, splitPoint_of_lt y (Fin.rev ⟨a, ha⟩).isLt, hs,
        hr] at e
      exact (ofLine_strictMono _ _).injective e
    · have e := congrFun (congrArg (fun z : TotalInf (d + k) l => z.1) h) (a - k)
      simpa only [splitPoint, Nat.sub_add_cancel (not_lt.1 ha)] using e
  · exact (splitPoint_addNat x j).symm.trans ((ht _).trans (splitPoint_addNat y j))

end Points

/-- Coordinates are read as heights in one direction after the other. -/
theorem splitPoint_succ {N : Fin (d + (k + 1)) → ℕ} (I : ∀ i, IntSimplex (N i) l)
    {N' : Fin (d + k) → ℕ} (h : ∀ i, N' i = N i.succ) (x : TotalInf d l) :
    splitPoint (k := k + 1) I x = splitPoint (d := d + k) (k := 1) I
      (splitPoint (fun i => (I i.succ).reindex (castHom (h i))) x) := by
  have hI : ∀ i s y, ofLine ((I i.succ).reindex (castHom (h i))) s y = ofLine (I i.succ) s y :=
    fun i s y => by simp only [ofLine, steepness, IntSimplex.reindex_a, IntSimplex.reindex_b,
      castHom_zero, castHom_last]
  refine Prod.ext (funext fun a => congrArg x.1 (by omega)) (Prod.ext (funext fun i => ?_) rfl)
  induction i using Fin.cases with
  | zero => exact (splitPoint_of_lt x (Nat.succ_pos k)).trans (Eq.trans (by simp [splitPoint])
      (splitPoint_of_lt (d := d + k) (k := 1) _ one_pos).symm)
  | succ i =>
    refine Eq.trans ?_ (splitPoint_addNat (d := d + k) (k := 1) _ i).symm
    by_cases hi : (i : ℕ) < k
    · refine (splitPoint_of_lt x (Nat.succ_lt_succ hi)).trans
        (Eq.trans ?_ (splitPoint_of_lt x hi).symm)
      rw [hI]
      exact congrArg (fun a => ofLine _ _ (x.1 a)) (by simp)
    · obtain ⟨j, rfl⟩ := exists_eq_addNat hi
      exact (splitPoint_addNat (k := k + 1) x j).trans (splitPoint_addNat x j).symm

/-- The map of points with `r` coordinates, with smooth maps `Θ` in the new directions. -/
def splitAmbient (r : ℕ) (Θ : Fin (d + k) → (Fin (l + 1) → ℝ) × ℝ → ℝ) (e : Ambient (k + r) d l) :
    Ambient r (d + k) l :=
  (fun b => e.1 (Fin.natAdd k b), fun i => if h : k ≤ (i : ℕ) then e.2.1 (i.subNat k h)
    else Θ i (e.2.2, e.1 (Fin.castAdd r (Fin.rev ⟨i, not_le.1 h⟩))), e.2.2)

section Ambient

variable {Θ : Fin (d + k) → (Fin (l + 1) → ℝ) × ℝ → ℝ} (hΘ : ∀ i, ContDiff ℝ ∞ (Θ i))

include hΘ

/-- The map is smooth. -/
theorem contDiff_splitAmbient : ContDiff ℝ ∞ (splitAmbient r Θ) := by
  refine ContDiff.prodMk (contDiff_pi.2 fun b => contDiff_pi.1 contDiff_fst _)
    (ContDiff.prodMk (contDiff_pi.2 fun i => ?_) contDiff_snd.snd)
  split_ifs with h
  · exact contDiff_pi.1 contDiff_snd.fst _
  · exact (hΘ i).comp (contDiff_snd.snd.prodMk (contDiff_pi.1 contDiff_fst _))

/-- The derivative of the map. -/
theorem fderiv_splitAmbient (e v : Ambient (k + r) d l) :
    fderiv ℝ (splitAmbient r Θ) e v = (fun b : Fin r => v.1 (Fin.natAdd k b), fun i : Fin (d + k) =>
      if h : k ≤ (i : ℕ) then v.2.1 (i.subNat k h)
      else fderiv ℝ (Θ i) (e.2.2, e.1 (Fin.castAdd r (Fin.rev ⟨i, not_le.1 h⟩)))
        (v.2.2, v.1 (Fin.castAdd r (Fin.rev ⟨i, not_le.1 h⟩))), v.2.2) := by
  have hd := ((contDiff_splitAmbient (r := r) hΘ).differentiable (by simp) e).hasFDerivAt
  refine Prod.ext (funext fun b => ?_) (Prod.ext (funext fun i => ?_) ?_)
  · exact DFunLike.congr_fun ((hasFDerivAt_pi'.1 hd.fst b).unique
      (hasFDerivAt_pi'.1 hasFDerivAt_fst (Fin.natAdd k b))) v
  · have hi := hasFDerivAt_pi'.1 hd.snd.fst i
    by_cases h : k ≤ (i : ℕ)
    · simp only [splitAmbient, dif_pos h] at hi ⊢
      exact DFunLike.congr_fun (hi.unique (hasFDerivAt_pi'.1
        (hasFDerivAt_fst.comp e hasFDerivAt_snd) (i.subNat k h))) v
    · simp only [splitAmbient, dif_neg h] at hi ⊢
      exact DFunLike.congr_fun (hi.unique (((hΘ i).differentiable (by simp) _).hasFDerivAt.comp e
        ((hasFDerivAt_snd.comp e hasFDerivAt_snd).prodMk (hasFDerivAt_pi'.1 hasFDerivAt_fst _)))) v
  · have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (E := Fin (k + r) → ℝ)
      (F := (Fin d → ℝ) × (Fin (l + 1) → ℝ)) (p := e)).snd
    exact DFunLike.congr_fun (hd.snd.snd.unique h2) v

/-- The derivative is injective where the maps `Θ` have no critical point along the line. -/
theorem injective_fderiv_splitAmbient {e : Ambient (k + r) d l}
    (he : ∀ i y, fderiv ℝ (Θ i) (e.2.2, y) (0, 1) ≠ 0) :
    Function.Injective (fderiv ℝ (splitAmbient r Θ) e) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  rw [fderiv_splitAmbient hΘ] at hv
  have h2 : v.2.2 = 0 := congrArg (fun z : Ambient r (d + k) l => z.2.2) hv
  have h1 : ∀ i : Fin (d + k), _ = (0 : ℝ) :=
    congrFun (congrArg (fun z : Ambient r (d + k) l => z.2.1) hv)
  refine Prod.ext (funext fun a => ?_) (Prod.ext (funext fun j => ?_) h2)
  · induction a using Fin.addCases with
    | left a =>
      obtain ⟨a, rfl⟩ := Fin.rev_surjective a
      have h3 := h1 (newDir d a)
      dsimp only at h3
      rw [dif_neg (show ¬k ≤ (newDir d a : ℕ) from not_le.2 a.isLt), h2] at h3
      have h4 : ((0 : Fin (l + 1) → ℝ), v.1 (Fin.castAdd r a.rev)) =
        v.1 (Fin.castAdd r a.rev) • (0, 1) := by simp
      have h5 := (congrArg _ h4).symm.trans h3
      rw [map_smul] at h5
      exact (smul_eq_zero.1 h5).resolve_right (he _ _)
    | right b => exact congrFun (congrArg (fun z : Ambient r (d + k) l => z.1) hv) b
  · have h3 := h1 (j.addNat k)
    dsimp only at h3
    rw [dif_pos (not_lt.1 (addNat_not_lt k j))] at h3
    exact (congrArg v.2.1 (Fin.ext (by simp))).trans h3

end Ambient

/-- The map of points with `r` coordinates. -/
def splitTotal (I : ∀ i, IntSimplex (K i) l) (x : Total (k + r) d l) : Total r (d + k) l :=
  (fun b => x.1 (Fin.natAdd k b), fun i => if h : k ≤ (i : ℕ) then x.2.1 (i.subNat k h)
    else ofLine (I i) x.2.2 (x.1 (Fin.castAdd r (Fin.rev ⟨i, not_le.1 h⟩))), x.2.2)

section Total

/-- Coordinates are split as those of the points of `ℝ^∞`. -/
theorem toInf_splitTotal (I : ∀ i, IntSimplex (K i) l) (x : Total (k + r) d l) :
    (splitTotal I x).toInf = splitPoint I x.toInf := by
  refine Prod.ext (funext fun a => ?_) (Prod.ext (funext fun i => ?_) rfl)
  · change extendZero r (fun b => x.1 (Fin.natAdd k b)) a = extendZero (k + r) x.1 (a + k)
    unfold extendZero
    by_cases h : a < r
    · rw [dif_pos h, dif_pos (by omega)]
      exact congrArg x.1 (Fin.ext (Nat.add_comm k a))
    · rw [dif_neg h, dif_neg (by omega)]
  · refine dite_congr rfl (fun _ => rfl) fun h => congrArg (ofLine (I i) x.2.2) ?_
    exact (show extendZero (k + r) x.1 (k - (i + 1)) = _ from dif_pos (by omega)).symm

/-- The preimages of a set for points with finitely many coordinates and for all. -/
theorem toInf_image_splitTotal (I : ∀ i, IntSimplex (K i) l) (M : Set (Total r (d + k) l)) :
    Total.toInf '' (splitTotal I ⁻¹' M) = splitPoint I ⁻¹' (Total.toInf '' M) := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, hx, toInf_splitTotal I x⟩
  · rintro ⟨y, hy, hz⟩
    have h0 : ∀ a, extendZero r y.1 a = z.1 (a + k) := congrFun (congrArg Prod.fst hz)
    have hx : Total.toInf ((fun a => z.1 a, z.2) : Total (k + r) d l) = z := by
      refine Prod.ext (funext fun a => ?_) rfl
      by_cases h : a < k + r
      · exact dif_pos h
      · refine (dif_neg h).trans ?_
        have := h0 (a - k)
        rw [Nat.sub_add_cancel (by omega)] at this
        exact (dif_neg (by omega)).symm.trans this
    exact ⟨_, Set.mem_preimage.2 (Total.toInf_injective ((toInf_splitTotal I _).trans
      ((congrArg _ hx).trans hz.symm)) ▸ hy), hx⟩

variable {I : ∀ i, IntSimplex (K i) l} {Θ : Fin (d + k) → (Fin (l + 1) → ℝ) × ℝ → ℝ}
  (hI : ∀ i s y, Θ i (s.1, y) = ofLine (I i) s y)

include hI

/-- The map of vector spaces extends that of points. -/
theorem toAmbient_splitTotal (x : Total (k + r) d l) :
    (splitTotal I x).toAmbient = splitAmbient r Θ x.toAmbient :=
  Prod.ext rfl (Prod.ext (funext fun _ =>
    dite_congr rfl (fun _ => rfl) fun _ => (hI _ _ _).symm) rfl)

/-- The preimages of a set of points in the two vector spaces. -/
theorem toAmbient_image_splitTotal (M : Set (Total r (d + k) l)) :
    Total.toAmbient '' (splitTotal I ⁻¹' M) = splitAmbient r Θ ⁻¹' (Total.toAmbient '' M) := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, hx, toAmbient_splitTotal hI x⟩
  · rintro ⟨y, hy, hz⟩
    have hs : y.2.2.1 = z.2.2 := congrArg (fun w : Ambient r (d + k) l => w.2.2) hz
    let x : Total (k + r) d l := (z.1, z.2.1, ⟨z.2.2, hs ▸ y.2.2.2⟩)
    have hx : splitTotal I x = y :=
      Total.toAmbient_injective ((toAmbient_splitTotal hI x).trans hz.symm)
    exact ⟨x, Set.mem_preimage.2 (hx.symm ▸ hy), rfl⟩

end Total

/-- A tuple of bordisms that lies over no interval in the new directions, with its coordinates in
these directions read as first coordinates in `ℝ^∞`. -/
theorem isPBordTuple_splitPoint {I : ∀ i, IntSimplex (K i) l}
    {M : Fin m → Set (TotalInf (d + k) l)} (h : IsPBordTuple n I M)
    (hM : ∀ β, AvoidsNew I (M β)) {K' : Fin d → ℕ} {I' : ∀ i, IntSimplex (K' i) l}
    (hK : ∀ j : Fin d, K' j = K (j.addNat k))
    (hI' : ∀ j : Fin d, I' j = (I (j.addNat k)).reindex (castHom (hK j))) :
    IsPBordTuple n I' fun β => splitPoint I ⁻¹' M β := by
  choose Θ hΘ hΘI using fun i => exists_contDiff_ofLine (I i)
  obtain ⟨⟨r, hr⟩, hd⟩ := h
  refine ⟨⟨k + r, fun β => ?_⟩, fun β β' hne => (hd hne).preimage _⟩
  obtain ⟨σ, rfl, hσ⟩ := hr β
  have hold : ∀ (x : Total (k + r) d l) (j : Fin d),
      (splitTotal σ.I x).2.1 (j.addNat k) = x.2.1 j := fun x j =>
    (congrArg (fun y => y.2.1 (j.addNat k)) (toInf_splitTotal σ.I x)).trans (splitPoint_addNat _ j)
  have hbox : ∀ x : Total (k + r) d l,
      (splitTotal σ.I x).2 ∈ boxFamily σ.I ↔ x.2 ∈ boxFamily I' := fun x =>
    (iff_of_eq (congrArg (fun y : TotalInf (d + k) l => y.2 ∈ boxFamily σ.I)
      (toInf_splitTotal σ.I x))).trans (splitPoint_mem_boxFamily_iff (fun j s => by
        rw [hI', IntSimplex.reindex_a, IntSimplex.reindex_b, castHom_zero, castHom_last]
        exact ⟨rfl, rfl⟩) x.toInf)
  have hcont : Continuous (splitTotal (r := r) σ.I) := by
    refine (continuous_pi fun b => (continuous_apply _).comp continuous_fst).prodMk
      ((continuous_pi fun i => ?_).prodMk continuous_snd.snd)
    split_ifs
    · exact (continuous_apply _).comp continuous_snd.fst
    · exact ((hΘ i).continuous.comp ((continuous_subtype_val.comp continuous_snd.snd).prodMk
        ((continuous_apply _).comp continuous_fst))).congr fun x => (hΘI i _ _).1
  have hbdd : IsBounded (Prod.fst '' (splitTotal σ.I ⁻¹' σ.M)) := by
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 σ.isBounded
    refine isBounded_iff_forall_norm_le.2 ⟨1 + |C|, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => ?_
    induction a using Fin.addCases with
    | left a =>
      obtain ⟨a, rfl⟩ := Fin.rev_surjective a
      obtain ⟨h1, h2⟩ := between_of_avoidsNew (hM β) (hσ.subset (Set.mem_image_of_mem _ hx))
        (σ.subset_box _ hx) (i := newDir d a) a.isLt
      have e : (splitTotal σ.I x).toInf.2.1 (newDir d a) =
        ofLine (σ.I (newDir d a)) x.2.2 (x.1 (a.rev.castAdd r)) := dif_neg (not_le.2 a.isLt)
      rw [e] at h1 h2
      exact (abs_le_one_of_ofLine _ _ h1.le h2.le).trans (le_add_of_nonneg_right (abs_nonneg C))
    | right b =>
      exact ((norm_le_pi_norm (splitTotal σ.I x).1 b).trans ((hC _ ⟨_, hx, rfl⟩).trans
        (le_abs_self C))).trans (le_add_of_nonneg_left zero_le_one)
  have hcl : ∀ x ∈ closure (splitTotal σ.I ⁻¹' σ.M), x.2 ∈ boxFamily I' →
      x ∈ splitTotal σ.I ⁻¹' σ.M := fun x hx hb =>
    σ.isClosed _ (hcont.closure_preimage_subset _ hx) ((hbox x).2 hb)
  have hΘI' : ∀ i s y, Θ i (s.1, y) = ofLine (σ.I i) s y := fun i s y => (hΘI i s y).1
  have hdim : Module.finrank ℝ (Ambient (k + r) d l) = Module.finrank ℝ (Ambient r (d + k) l) := by
    rw [finrank_ambient, finrank_ambient]
    omega
  have hinj : ∀ x : Total (k + r) d l,
      Function.Injective (fderiv ℝ (splitAmbient r Θ) x.toAmbient) := fun x =>
    injective_fderiv_splitAmbient hΘ fun i y => (hΘI i x.2.2 y).2
  refine ⟨{ I := I', M := splitTotal σ.I ⁻¹' σ.M
            subset_box := fun x hx => (hbox x).1 (σ.subset_box _ hx)
            isBounded := hbdd
            isClosed := hcl
            proper := fun C hC hCc => isCompact_inter_preimage_of_isBounded hbdd hcl hC hCc
            submersion := fun x hx => ?_
            cut_submersive := fun i j x hx h1 h2 => ?_ }, rfl,
    (toInf_image_splitTotal σ.I σ.M).trans (congrArg _ hσ)⟩
  · rw [toAmbient_image_splitTotal hΘI']
    have hσx := σ.submersion _ hx
    rw [toAmbient_splitTotal hΘI'] at hσx
    exact isSubmersiveOnAt_preimage (contDiff_splitAmbient hΘ) hdim (hinj x) (q := id)
      Function.injective_id (fun _ => Iff.rfl) (fun e => by rw [fderiv_splitAmbient hΘ]; rfl) hσx
  · rw [toAmbient_image_splitTotal hΘI']
    rw [hI', IntSimplex.reindex_a, ← hold] at h1
    rw [hI', IntSimplex.reindex_b, ← hold] at h2
    have hσx := σ.cut_submersive (i.addNat k) (castHom (hK i) j) _ hx h1 h2
    rw [toAmbient_splitTotal hΘI'] at hσx
    refine isSubmersiveOnAt_preimage (contDiff_splitAmbient hΘ) hdim (hinj x)
      (q := fun w => (fun a => w.1 (subDir k i a), w.2)) (fun v w hvw => ?_)
      (fun w => and_congr_left' (iff_of_true trivial trivial)) (fun e => ?_) hσx
    · refine Prod.ext (funext fun a => ?_) (congrArg (fun z => z.2) hvw)
      have ha : subDir k i ⟨a.1.addNat k, (Fin.addNat_le_addNat_iff k).2 a.2⟩ = a :=
        Subtype.ext (Fin.ext (by simp [subDir]))
      exact ha ▸ congrFun (congrArg (fun z => z.1) hvw) _
    · rw [fderiv_splitAmbient hΘ]
      exact Prod.ext (funext fun a => dif_pos ((Nat.le_add_left k i).trans (Fin.le_def.1 a.2))) rfl

end FurtherTheory
