import Canon.Lemmas.HigherFusion.Ribbon.Regions.Reparametrisation
import Canon.Lemmas.HigherFusion.Ribbon.Strata.Basic

/-!
# Operators on bundles over the simplex

Families of bundles over the simplex pull back along smooth maps of the parameters and along the
operators of the simplex.

## Main definitions

* `HigherFusion.Region.SimplexBundle.pull`, `HigherFusion.Region.SimplexBundle.reindex`: the two
  kinds of operators on bundles.
-/

open Set
open scoped ContDiff

noncomputable section

namespace HigherFusion.Region

open ParameterSpace (cube IsSmooth isSmooth_fst isSmooth_snd)

variable {P Q : ParameterSpace} {m n q : ℕ}

/-- The faces of the cubes are closed. -/
theorem isClosed_face (i j : ℕ) : IsClosed (face i j) := by
  simp only [face, mem_Icc, ofPred_and, ofPred_forall]
  exact (isClosed_iInter fun k => (isClosed_le continuous_const (continuous_apply k)).inter
    (isClosed_le (continuous_apply k) continuous_const)).inter
      (isClosed_iInter fun h => isClosed_eq (continuous_apply _) continuous_const)

/-- The projections of the cubes respect the faces. -/
theorem lower_mem_face {a i j : ℕ} (h : i ≤ j) {u : Fin j → ℝ} (hu : u ∈ face a j) :
    lower h u ∈ face a i :=
  ⟨fun k => hu.1 (k.castLE h), fun h' => hu.2 (h'.trans_le h)⟩

/-- The coordinates over a lower stratum depend smoothly on those over a higher one. -/
theorem isSmooth_lower {i j : ℕ} (h : i ≤ j) :
    IsSmooth (P := P.prod (cube j)) (Q := P.prod (cube i)) (Prod.map id (lower h)) :=
  (isSmooth_fst (Q := cube j)).prodMk
    (contDiff_pi.2 fun k => (contDiff_apply ℝ ℝ (k.castLE h)).comp contDiff_snd)

/-- The map of the cubes of an operator of the simplex. -/
def unzipMap (θ : Fin (m + 1) →o Fin (n + 1)) (j : Fin (m + 1)) (u : Fin j → ℝ) : Fin (θ j) → ℝ :=
  fun k => ∏ i : Fin j, if (θ ⟨i, i.2.trans j.2⟩ : ℕ) = k then u i else 1

/-- The map of the cubes is smooth. -/
theorem isSmooth_unzipMap (θ : Fin (m + 1) →o Fin (n + 1)) (j : Fin (m + 1)) :
    IsSmooth (P := cube j) (Q := cube (θ j)) (unzipMap θ j) := by
  have h : ∀ k, ContDiff ℝ ∞ fun u : Fin j → ℝ => unzipMap θ j u k := fun k =>
    contDiff_prod fun i _ => by
      split_ifs
      exacts [contDiff_apply ℝ ℝ i, contDiff_const]
  exact contDiff_pi.2 h

/-- The map of the cubes preserves the cubes. -/
theorem unzipMap_mem (θ : Fin (m + 1) →o Fin (n + 1)) (j : Fin (m + 1)) {u : Fin j → ℝ}
    (hu : ∀ i, u i ∈ Icc 0 1) (k : Fin (θ j)) : unzipMap θ j u k ∈ Icc 0 1 := by
  have h : ∀ i : Fin j, (if (θ ⟨i, i.2.trans j.2⟩ : ℕ) = k then u i else 1) ∈ Icc (0 : ℝ) 1 :=
    fun i => by split_ifs; exacts [hu i, ⟨zero_le_one, le_rfl⟩]
  exact ⟨Finset.prod_nonneg fun i _ => (h i).1,
    Finset.prod_le_one (fun i _ => (h i).1) fun i _ => (h i).2⟩

/-- The map of the cubes preserves the part of the cubes over the stratum. -/
theorem unzipMap_mem_Ioc (θ : Fin (m + 1) →o Fin (n + 1)) (j : Fin (m + 1)) {u : Fin j → ℝ}
    (hu : ∀ i, u i ∈ Ioc 0 1) (k : Fin (θ j)) : unzipMap θ j u k ∈ Ioc 0 1 := by
  refine ⟨Finset.prod_pos fun i _ => ?_,
    (unzipMap_mem θ j (fun i => Ioc_subset_Icc_self (hu i)) k).2⟩
  split_ifs
  exacts [(hu i).1, zero_lt_one]

/-- The map of the cubes respects the faces. -/
theorem unzipMap_mem_face (θ : Fin (m + 1) →o Fin (n + 1)) {i j : Fin (m + 1)} (h : i ≤ j)
    {u : Fin j → ℝ} (hu : u ∈ face i j) : unzipMap θ j u ∈ face (θ i) (θ j) := by
  refine ⟨unzipMap_mem θ j hu.1, fun h' => ?_⟩
  have hij : i < j := lt_of_le_of_ne h fun e => by
    subst e
    exact lt_irrefl _ h'
  exact Finset.prod_eq_zero (Finset.mem_univ ⟨i, hij⟩) ((if_pos rfl).trans (hu.2 hij))

/-- A coordinate that vanishes comes from one that vanishes. -/
theorem exists_eq_zero_of_unzipMap_eq_zero (θ : Fin (m + 1) →o Fin (n + 1)) {j : Fin (m + 1)}
    {u : Fin j → ℝ} {k : Fin (θ j)} (h : unzipMap θ j u k = 0) :
    ∃ i : Fin j, (θ ⟨i, i.2.trans j.2⟩ : ℕ) = k ∧ u i = 0 := by
  obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 h
  split_ifs at hi with hk
  exacts [⟨i, hk, hi⟩, absurd hi one_ne_zero]

/-- The map of the cubes respects the projections to lower strata. -/
theorem lower_unzipMap (θ : Fin (m + 1) →o Fin (n + 1)) {i j : Fin (m + 1)} (h : i ≤ j)
    (u : Fin j → ℝ) :
    lower (θ.monotone h) (unzipMap θ j u) = unzipMap θ i (lower h u) := by
  funext k
  refine (Fintype.prod_of_injective (Fin.castLE h) (Fin.castLE_injective h) _ _ (fun l hl => ?_)
    fun _ => rfl).symm
  refine if_neg fun e => hl ⟨⟨l, ?_⟩, rfl⟩
  by_contra hi
  exact absurd (θ.monotone (a := i) (b := ⟨l, l.2.trans j.2⟩) (not_lt.1 hi))
    (not_le.2 (Fin.lt_def.2 (e.trans_lt k.2)))

/-- The map of the cubes respects the vertices. -/
theorem unzipMap_one (θ : Fin (m + 1) →o Fin (n + 1)) (j : Fin (m + 1)) : unzipMap θ j 1 = 1 := by
  funext k
  simp [unzipMap]

/-- The map of the cubes of the identity. -/
theorem unzipMap_id (j : Fin (n + 1)) (u : Fin j → ℝ) : unzipMap OrderHom.id j u = u := by
  funext k
  exact (Finset.prod_eq_single k (fun i _ h => if_neg fun e => h (Fin.ext e))
    fun h => absurd (Finset.mem_univ k) h).trans (if_pos rfl)

/-- The map of the cubes of a composite. -/
theorem unzipMap_comp {l : ℕ} (θ : Fin (m + 1) →o Fin (n + 1)) (φ : Fin (l + 1) →o Fin (m + 1))
    (j : Fin (l + 1)) (u : Fin j → ℝ) :
    unzipMap (θ.comp φ) j u = unzipMap θ (φ j) (unzipMap φ j u) := by
  funext k
  have h : ∀ a : Fin (φ j), (if (θ ⟨a, a.2.trans (φ j).2⟩ : ℕ) = k then unzipMap φ j u a else 1) =
      ∏ i : Fin j, if (θ ⟨a, a.2.trans (φ j).2⟩ : ℕ) = k ∧ (φ ⟨i, i.2.trans j.2⟩ : ℕ) = a then u i
        else 1 := fun a => by
    by_cases ha : (θ ⟨a, a.2.trans (φ j).2⟩ : ℕ) = k
    · simp only [ha, if_true, true_and, unzipMap]
    · simp only [ha, if_false, false_and, Finset.prod_const_one]
  refine Eq.trans ?_ (Finset.prod_congr rfl fun a _ => (h a).symm)
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ => ?_
  let b := φ ⟨i, i.2.trans j.2⟩
  by_cases hb : b < φ j
  · refine Eq.trans ?_ (Finset.prod_eq_single (⟨b, hb⟩ : Fin (φ j)) (fun a _ ha => if_neg fun e =>
      ha (Fin.ext e.2.symm)) fun h => absurd (Finset.mem_univ _) h).symm
    exact if_congr (and_iff_left rfl).symm rfl rfl
  · refine (if_neg fun e => ?_).trans (Finset.prod_eq_one fun a _ => if_neg fun e => hb ?_).symm
    · exact absurd (θ.monotone (not_lt.1 hb)) (not_le.2 (Fin.lt_def.2 (e.trans_lt k.2)))
    · exact Fin.lt_def.2 (e.2.trans_lt a.2)

namespace SimplexBundle

/-- Bundles with the same fibres, the same resolutions and the same link maps and frames on them are
equal. -/
theorem ext_of_mem {b c : SimplexBundle P n} (hD : b.fibre = c.fibre) (hU : b.U = c.U)
    (h : ∀ (i j : Fin (n + 1)) (h : i ≤ j), ∀ x ∈ b.U j, x.2.2 ∈ face i j →
      b.link i j h x = c.link i j h x ∧ b.frame i j h x = c.frame i j h x) : b = c := by
  have H : ∀ (i j : Fin (n + 1)) (hij : i ≤ j) x,
      b.link i j hij x = c.link i j hij x ∧ b.frame i j hij x = c.frame i j hij x :=
    fun i j hij x => by
      by_cases hx : x ∈ b.U j ∩ {x | x.2.2 ∈ face i j}
      · exact h i j hij x hx.1 hx.2
      · have h₁ := (b.isFramedMap i j hij).eq_zero x hx
        have h₂ := (c.isFramedMap i j hij).eq_zero x (hU ▸ hx)
        exact ⟨h₁.1.trans h₂.1.symm, h₁.2.trans h₂.2.symm⟩
  exact SimplexBundle.ext hD hU
    (funext fun i => funext fun j => funext fun h => funext fun x => (H i j h x).1)
    (funext fun i => funext fun j => funext fun h => funext fun x => (H i j h x).2)

/-- The family of bundles over the parameters `P` given by one over `Q`. -/
def pull (b : SimplexBundle Q n) (g : P.Point → Q.Point) (hg : IsSmooth g) : SimplexBundle P n where
  fibre j := (b.fibre j).pull g
  U j := {x | (x.1, g x.2.1, x.2.2) ∈ b.U j}
  link i j h x := b.link i j h (x.1, g x.2.1, x.2.2)
  frame i j h x := b.frame i j h (x.1, g x.2.1, x.2.2)
  subset j _ hx := b.subset j _ hx
  generic j _ hx hu := b.generic j _ hx hu
  isFramedMap i j h := Map.isFramedMap_pull (P := P.prod (cube j)) (Q := Q.prod (cube j))
    ⟨_, _, _, b.isFramedMap i j h⟩ (g := Prod.map g id)
      ((hg.comp (isSmooth_fst (Q := cube j))).prodMk contDiff_snd)
  refl j _ hx := b.refl j _ hx
  trans i j k h h' _ hx := b.trans i j k h h' _ hx

/-- The resolutions are open in the products of the fibres with the closed cubes. -/
theorem exists_isOpen (b : SimplexBundle P n) (j : Fin (n + 1)) : ∃ O, IsOpen O ∧
    b.U j = O ∩ {x | (x.1, x.2.1) ∈ (b.fibre j).space ∧ ∀ k, x.2.2 k ∈ Icc 0 1} := by
  obtain ⟨O, hO, h⟩ := (b.isFramedMap j j le_rfl).exists_isOpen
  refine ⟨O, hO, Set.ext fun x => ⟨fun hx => ⟨(h.le ⟨hx, (b.subset j x hx).2, ?_⟩).1,
    b.subset j x hx⟩, fun hx => (h.ge ⟨hx.1, hx.2.1, hx.2.2, ?_⟩).1⟩⟩ <;>
  exact fun h => absurd h (lt_irrefl _)

/-- The link maps lead to the resolutions. -/
theorem toLower_mem (b : SimplexBundle P n) {i j : Fin (n + 1)} (h : i ≤ j)
    {x : (P.prod (cube j)).Space} (hx : x ∈ b.U j) (hi : x.2.2 ∈ face i j) :
    toLower h x (b.link i j h x) ∈ b.U i :=
  ((b.isFramedMap i j h).mapsTo x ⟨hx, hi⟩).2

/-- The point of the resolution over which a point lies under an operator of the simplex. -/
def unzipPoint (θ : Fin (m + 1) →o Fin (n + 1)) (j : Fin (m + 1)) (x : (P.prod (cube j)).Space) :
    (P.prod (cube (θ j))).Space :=
  (x.1, x.2.1, unzipMap θ j x.2.2)

/-- The identity leaves the points where they are. -/
theorem unzipPoint_id (j : Fin (n + 1)) (x : (P.prod (cube j)).Space) :
    unzipPoint OrderHom.id j x = x :=
  Prod.ext rfl (Prod.ext rfl (unzipMap_id j x.2.2))

/-- The points under a composite. -/
theorem unzipPoint_comp {l : ℕ} (θ : Fin (m + 1) →o Fin (n + 1)) (φ : Fin (l + 1) →o Fin (m + 1))
    (j : Fin (l + 1)) (x : (P.prod (cube j)).Space) :
    unzipPoint (θ.comp φ) j x = unzipPoint θ (φ j) (unzipPoint φ j x) :=
  Prod.ext rfl (Prod.ext rfl (unzipMap_comp θ φ j x.2.2))

/-- The parameters of the point of the resolution depend smoothly on those of the point. -/
theorem isSmooth_unzipPoint (θ : Fin (m + 1) →o Fin (n + 1)) (j : Fin (m + 1)) :
    IsSmooth (P := P.prod (cube j)) (Q := P.prod (cube (θ j))) (Prod.map id (unzipMap θ j)) :=
  (isSmooth_fst (Q := cube j)).prodMk ((isSmooth_unzipMap θ j).comp isSmooth_snd)

/-- The points of a resolution over a face, for the restriction along an operator. -/
def reindexSet (θ : Fin (m + 1) →o Fin (n + 1)) (b : SimplexBundle P n) (i j : Fin (m + 1)) :
    Set (P.prod (cube j)).Space :=
  {x | x.2.2 ∈ face i j ∧ unzipPoint θ j x ∈ b.U (θ j)}

/-- Projections to lower strata commute with operators. -/
theorem unzipPoint_toLower (θ : Fin (m + 1) →o Fin (n + 1)) {i j : Fin (m + 1)} (h : i ≤ j)
    (x : (P.prod (cube j)).Space) (y : Fin 3 → ℝ) :
    unzipPoint θ i (toLower h x y) = toLower (θ.monotone h) (unzipPoint θ j x) y :=
  Prod.ext rfl (Prod.ext rfl (lower_unzipMap θ h x.2.2).symm)

/-- The restriction of a family of bundles along an operator of the simplex. -/
def reindex (θ : Fin (m + 1) →o Fin (n + 1)) (b : SimplexBundle P n) : SimplexBundle P m where
  fibre j := b.fibre (θ j)
  U j := b.reindexSet θ j j
  link i j h := (b.reindexSet θ i j).indicator fun x =>
    b.link (θ i) (θ j) (θ.monotone h) (unzipPoint θ j x)
  frame i j h := (b.reindexSet θ i j).indicator fun x =>
    b.frame (θ i) (θ j) (θ.monotone h) (unzipPoint θ j x)
  subset j x hx := ⟨(b.subset _ _ hx.2).1, hx.1.1⟩
  generic j x hx hu :=
    ⟨⟨fun k => Ioc_subset_Icc_self (hu k), fun h => absurd h (lt_irrefl _)⟩,
      b.generic _ _ hx (unzipMap_mem_Ioc θ j hu)⟩
  isFramedMap i j h := by
    have hf := Map.isFramedMap_pull ⟨_, _, _, b.isFramedMap (θ i) (θ j) (θ.monotone h)⟩
      (isSmooth_unzipPoint θ j)
    have hj : ∀ u : Fin j → ℝ, u ∈ face i j → u ∈ face j j := fun u hu =>
      ⟨hu.1, fun h => absurd h (lt_irrefl _)⟩
    have hl : ∀ x : (P.prod (cube j)).Space, (x.1, x.2.1, lower (θ.monotone h)
        (unzipMap θ j x.2.2)) = unzipPoint θ i (x.1, x.2.1, lower h x.2.2) := fun x =>
      Prod.ext rfl (Prod.ext rfl (lower_unzipMap θ h x.2.2))
    have hU : b.reindexSet θ i j = b.reindexSet θ j j ∩ {x | x.2.2 ∈ face i j} :=
      Set.ext fun x => ⟨fun hx => ⟨⟨hj _ hx.1, hx.2⟩, hx.1⟩, fun hx => ⟨hx.2, hx.1.2⟩⟩
    have H := hf.restrictParam (S := {s | s.2 ∈ face i j})
      (R' := resolved (b.fibre (θ j)) {x | x.2.2 ∈ face i j})
      (K' := (resolved (b.fibre (θ i)) (b.reindexSet θ i i)).pull (Prod.map id (lower h)))
      (U' := b.reindexSet θ i j)
      ((isClosed_face i j).preimage continuous_snd)
      (fun x => ⟨fun hx => ⟨hx.1, hx.2, unzipMap_mem_face θ h hx.1⟩, fun hx => ⟨hx.1, hx.2.1⟩⟩)
      (fun x => ⟨fun hx => ⟨hx.2, hx.1, unzipMap_mem_face θ h hx.2⟩, fun hx => ⟨hx.2.1, hx.1⟩⟩)
      (fun x hx => ⟨hx.1, ((hl x) ▸ hx.2.2 : _ ∈ b.U (θ i))⟩)
      (fun x hx hS => ⟨hx.1, lower_mem_face h hS, ((hl x).symm ▸ hx.2 : _ ∈ b.U (θ i))⟩)
      rfl rfl rfl rfl
    exact (congrArg (fun V => IsFramedMap _ _ V _ _) hU).mp H
  refl j x hx := by
    have h := b.refl (θ j) _ hx.2
    exact ⟨(indicator_of_mem hx _).trans h.1, fun t => (congrFun (indicator_of_mem hx _) t).trans
      (h.2 t)⟩
  trans i j k h h' x hx hi hj := by
    have hjk : x ∈ b.reindexSet θ j k := ⟨hj, hx.2⟩
    have hik : x ∈ b.reindexSet θ i k := ⟨hi, hx.2⟩
    have hl := b.toLower_mem (θ.monotone h') hx.2 (unzipMap_mem_face θ h' hj)
    rw [← unzipPoint_toLower θ h'] at hl
    have hij : toLower h' x (b.link (θ j) (θ k) (θ.monotone h') (unzipPoint θ k x)) ∈
      b.reindexSet θ i j := ⟨lower_mem_face h' hi, hl⟩
    have H := b.trans _ _ _ (θ.monotone h) (θ.monotone h') _ hx.2
      (unzipMap_mem_face θ (h.trans h') hi) (unzipMap_mem_face θ h' hj)
    rw [← unzipPoint_toLower θ h'] at H
    simp only [indicator_of_mem hjk, indicator_of_mem hik, indicator_of_mem hij]
    exact H

/-- The link maps of a restriction. -/
theorem reindex_of_mem (θ : Fin (m + 1) →o Fin (n + 1)) (b : SimplexBundle P n) {i j : Fin (m + 1)}
    (h : i ≤ j) {x : (P.prod (cube j)).Space} (hx : x ∈ b.reindexSet θ i j) :
    (b.reindex θ).link i j h x = b.link (θ i) (θ j) (θ.monotone h) (unzipPoint θ j x) ∧
      (b.reindex θ).frame i j h x = b.frame (θ i) (θ j) (θ.monotone h) (unzipPoint θ j x) :=
  ⟨indicator_of_mem hx fun x => b.link (θ i) (θ j) (θ.monotone h) (unzipPoint θ j x),
    indicator_of_mem hx fun x => b.frame (θ i) (θ j) (θ.monotone h) (unzipPoint θ j x)⟩

/-- Restriction along the identity changes nothing. -/
theorem reindex_id (b : SimplexBundle P n) : b.reindex OrderHom.id = b := by
  have h := fun (j : Fin (n + 1)) => unzipPoint_id (P := P) j
  have hU : (b.reindex OrderHom.id).U = b.U := funext fun j => Set.ext fun x =>
    ⟨fun hx => (congrArg (· ∈ b.U j) (h j x)).mp hx.2,
      fun hx => ⟨⟨(b.subset j x hx).2, fun h => absurd h (lt_irrefl _)⟩,
        (congrArg (· ∈ b.U j) (h j x)).mpr hx⟩⟩
  refine ext_of_mem rfl hU fun i j hij x hx hi => ?_
  have H := b.reindex_of_mem OrderHom.id hij (x := x) ⟨hi, hx.2⟩
  exact ⟨H.1.trans (congrArg (b.link i j hij) (h j x)),
    H.2.trans (congrArg (b.frame i j hij) (h j x))⟩

/-- Restriction in two steps is restriction along the composite. -/
theorem reindex_comp {l : ℕ} (θ : Fin (m + 1) →o Fin (n + 1)) (φ : Fin (l + 1) →o Fin (m + 1))
    (b : SimplexBundle P n) : b.reindex (θ.comp φ) = (b.reindex θ).reindex φ := by
  have h := fun j => unzipPoint_comp (P := P) θ φ j
  have hiff : ∀ (i j : Fin (l + 1)) (_ : i ≤ j) x, x ∈ b.reindexSet (θ.comp φ) i j ↔
      x ∈ (b.reindex θ).reindexSet φ i j := fun i j hij x =>
    and_congr_right fun hx => (iff_of_eq (congrArg (· ∈ b.U (θ (φ j))) (h j x))).trans
      (and_iff_right (unzipMap_mem_face φ le_rfl
        ⟨hx.1, fun h => absurd h (lt_irrefl _)⟩)).symm
  have hU : (b.reindex (θ.comp φ)).U = ((b.reindex θ).reindex φ).U := funext fun j =>
    Set.ext fun x => hiff j j le_rfl x
  refine ext_of_mem rfl hU fun i j hij x hx hi => ?_
  have hx₁ : x ∈ b.reindexSet (θ.comp φ) i j := ⟨hi, hx.2⟩
  have hx₂ := (hiff i j hij x).1 hx₁
  have H₁ := b.reindex_of_mem (θ.comp φ) hij hx₁
  have H₂ := (b.reindex θ).reindex_of_mem φ hij hx₂
  have H₃ := b.reindex_of_mem θ (φ.monotone hij) (x := unzipPoint φ j x)
    ⟨unzipMap_mem_face φ hij hi, hx₂.2.2⟩
  exact ⟨(H₁.1.trans (congrArg (b.link (θ (φ i)) (θ (φ j)) _) (h j x))).trans
      (H₂.1.trans H₃.1).symm,
    (H₁.2.trans (congrArg (b.frame (θ (φ i)) (θ (φ j)) _) (h j x))).trans (H₂.2.trans H₃.2).symm⟩

end SimplexBundle

namespace BundleChain

open SimplexBundle

/-- Chains of the same bundles with the same isomorphisms and frames on the resolutions are
equal. -/
theorem ext_of_mem {c d : BundleChain P q n} (hb : c.bundle = d.bundle)
    (h : ∀ a b j, ∀ x ∈ (c.bundle a).U j, c.iso a b j x = d.iso a b j x ∧
      c.isoFrame a b j x = d.isoFrame a b j x) : c = d := by
  have H : ∀ a b j x, c.iso a b j x = d.iso a b j x ∧ c.isoFrame a b j x = d.isoFrame a b j x :=
    fun a b j x => by
      by_cases hx : x ∈ (c.bundle a).U j
      · exact h a b j x hx
      · have h₁ := (c.isFramedMap a b j).eq_zero x hx
        have h₂ := (d.isFramedMap a b j).eq_zero x (hb ▸ hx)
        exact ⟨h₁.1.trans h₂.1.symm, h₁.2.trans h₂.2.symm⟩
  exact BundleChain.ext hb
    (funext fun a => funext fun b => funext fun j => funext fun x => (H a b j x).1)
    (funext fun a => funext fun b => funext fun j => funext fun x => (H a b j x).2)

/-- The chain over the parameters `P` given by one over `Q`. -/
def pull (c : BundleChain Q q n) (g : P.Point → Q.Point) (hg : IsSmooth g) : BundleChain P q n where
  bundle a := (c.bundle a).pull g hg
  iso a b j x := c.iso a b j (x.1, g x.2.1, x.2.2)
  isoFrame a b j x := c.isoFrame a b j (x.1, g x.2.1, x.2.2)
  isFramedMap a b j := Map.isFramedMap_pull (P := P.prod (cube j)) (Q := Q.prod (cube j))
    ⟨_, _, _, c.isFramedMap a b j⟩ (g := Prod.map g id)
      ((hg.comp (isSmooth_fst (Q := cube j))).prodMk contDiff_snd)
  refl a j _ hx := c.refl a j _ hx
  trans a b d j _ hx := c.trans a b d j _ hx
  link a b i j h _ hx := c.link a b i j h _ hx

/-- Pulling back along equal maps. -/
theorem pull_congr (c : BundleChain Q q n) {g g' : P.Point → Q.Point} (h : g = g')
    {hg : IsSmooth g} {hg' : IsSmooth g'} : c.pull g hg = c.pull g' hg' := by
  subst h
  rfl

/-- Some of the bundles of a chain with their isomorphisms. -/
def select {p : ℕ} (β : Fin (p + 1) → Fin (q + 1)) (c : BundleChain P q n) :
    BundleChain P p n where
  bundle a := c.bundle (β a)
  iso a b := c.iso (β a) (β b)
  isoFrame a b := c.isoFrame (β a) (β b)
  isFramedMap a b := c.isFramedMap (β a) (β b)
  refl a := c.refl (β a)
  trans a b d := c.trans (β a) (β b) (β d)
  link a b := c.link (β a) (β b)

/-- The isomorphisms of a chain lead to the resolutions. -/
theorem iso_mem (c : BundleChain P q n) (a b : Fin (q + 1)) {j : Fin (n + 1)}
    {x : (P.prod (cube j)).Space} (hx : x ∈ (c.bundle a).U j) :
    (c.iso a b j x, x.2) ∈ (c.bundle b).U j :=
  ((c.isFramedMap a b j).mapsTo x hx).2

/-- The isomorphisms of a restriction. -/
def reindexIso (θ : Fin (m + 1) →o Fin (n + 1)) (c : BundleChain P q n) (a b : Fin (q + 1))
    (j : Fin (m + 1)) : (P.prod (cube j)).Space → Fin 3 → ℝ :=
  ((c.bundle a).reindexSet θ j j).indicator fun x => c.iso a b (θ j) (unzipPoint θ j x)

/-- The homotopies of frames of the isomorphisms of a restriction. -/
def reindexIsoFrame (θ : Fin (m + 1) →o Fin (n + 1)) (c : BundleChain P q n) (a b : Fin (q + 1))
    (j : Fin (m + 1)) : (P.prod (cube j)).Space → unitInterval → Matrix (Fin 3) (Fin 3) ℝ :=
  ((c.bundle a).reindexSet θ j j).indicator fun x => c.isoFrame a b (θ j) (unzipPoint θ j x)

/-- The isomorphisms of a restriction on the resolutions. -/
theorem reindexIso_of_mem (θ : Fin (m + 1) →o Fin (n + 1)) (c : BundleChain P q n)
    (a b : Fin (q + 1)) {j : Fin (m + 1)} {x : (P.prod (cube j)).Space}
    (hx : x ∈ (c.bundle a).reindexSet θ j j) :
    c.reindexIso θ a b j x = c.iso a b (θ j) (unzipPoint θ j x) ∧
      c.reindexIsoFrame θ a b j x = c.isoFrame a b (θ j) (unzipPoint θ j x) :=
  ⟨indicator_of_mem hx fun x => c.iso a b (θ j) (unzipPoint θ j x),
    indicator_of_mem hx fun x => c.isoFrame a b (θ j) (unzipPoint θ j x)⟩

/-- The isomorphisms of a restriction lead to the resolutions. -/
theorem reindexIso_mem (θ : Fin (m + 1) →o Fin (n + 1)) (c : BundleChain P q n)
    (a b : Fin (q + 1)) {j : Fin (m + 1)} {x : (P.prod (cube j)).Space}
    (hx : x ∈ (c.bundle a).reindexSet θ j j) :
    (c.reindexIso θ a b j x, x.2) ∈ (c.bundle b).reindexSet θ j j := by
  rw [(c.reindexIso_of_mem θ a b hx).1]
  exact ⟨hx.1, c.iso_mem a b hx.2⟩

/-- The restriction of a chain along an operator of the simplex. -/
def reindex (θ : Fin (m + 1) →o Fin (n + 1)) (c : BundleChain P q n) : BundleChain P q m where
  bundle a := (c.bundle a).reindex θ
  iso := c.reindexIso θ
  isoFrame := c.reindexIsoFrame θ
  isFramedMap a b j :=
    have h := Map.isFramedMap_pull ⟨_, _, _, c.isFramedMap a b (θ j)⟩ (isSmooth_unzipPoint θ j)
    h.restrictParam (S := {s | s.2 ∈ face j j}) ((isClosed_face j j).preimage continuous_snd)
      (fun _ => Iff.rfl) (fun _ => and_left_comm) (fun _ hx => ⟨hx.1, hx.2.2⟩)
      (fun _ hx hS => ⟨hx.1, hS, hx.2⟩) rfl rfl rfl rfl
  refl a j x hx := by
    have h := c.reindexIso_of_mem θ a a hx
    rw [h.1, h.2]
    exact c.refl a (θ j) _ hx.2
  trans a b d j x hx := by
    have h₁ := c.reindexIso_of_mem θ a b hx
    have h₂ := c.reindexIso_of_mem θ a d hx
    have h₃ := c.reindexIso_of_mem θ b d (c.reindexIso_mem θ a b hx)
    rw [h₃.1, h₃.2, h₁.1, h₁.2, h₂.1, h₂.2]
    exact c.trans a b d (θ j) _ hx.2
  link a b i j h x hx hi := by
    have hx' : x ∈ (c.bundle a).reindexSet θ i j := ⟨hi, hx.2⟩
    have h₁ := c.reindexIso_of_mem θ a b hx
    have hb := c.reindexIso_mem θ a b hx
    have h₂ := (c.bundle b).reindex_of_mem θ h (x := (c.reindexIso θ a b j x, x.2)) ⟨hi, hb.2⟩
    have h₃ := (c.bundle a).reindex_of_mem θ h hx'
    have h₄ := c.reindexIso_of_mem θ a b (((c.bundle a).reindex θ).toLower_mem h hx hi)
    rw [h₂.1, h₂.2, h₄.1, h₄.2, h₁.1, h₁.2, h₃.1, h₃.2, unzipPoint_toLower]
    exact c.link a b (θ i) (θ j) (θ.monotone h) _ hx.2 (unzipMap_mem_face θ h hi)

/-- Restriction along the identity changes nothing. -/
theorem reindex_id (c : BundleChain P q n) : c.reindex OrderHom.id = c := by
  refine ext_of_mem (funext fun a => (c.bundle a).reindex_id) fun a b j x hx => ?_
  have h := c.reindexIso_of_mem OrderHom.id a b hx
  have e := unzipPoint_id j x
  exact ⟨h.1.trans (congrArg (c.iso a b j) e), h.2.trans (congrArg (c.isoFrame a b j) e)⟩

/-- Restriction in two steps is restriction along the composite. -/
theorem reindex_comp {l : ℕ} (θ : Fin (m + 1) →o Fin (n + 1)) (φ : Fin (l + 1) →o Fin (m + 1))
    (c : BundleChain P q n) : c.reindex (θ.comp φ) = (c.reindex θ).reindex φ := by
  refine ext_of_mem (funext fun a => (c.bundle a).reindex_comp θ φ) fun a b j x hx => ?_
  have hx' : x ∈ ((c.bundle a).reindex θ).reindexSet φ j j :=
    (congrArg (fun d => x ∈ d.U j) ((c.bundle a).reindex_comp θ φ)).mp hx
  have h₁ := c.reindexIso_of_mem (θ.comp φ) a b hx
  have h₂ := (c.reindex θ).reindexIso_of_mem φ a b hx'
  have h₃ := c.reindexIso_of_mem θ a b hx'.2
  have e := unzipPoint_comp θ φ j x
  exact ⟨(h₁.1.trans (congrArg (c.iso a b (θ (φ j))) e)).trans (h₂.1.trans h₃.1).symm,
    (h₁.2.trans (congrArg (c.isoFrame a b (θ (φ j))) e)).trans (h₂.2.trans h₃.2).symm⟩

/-- Rigid chains pull back to rigid chains. -/
theorem IsRigid.pull {c : BundleChain Q q n} (hc : c.IsRigid) (g : P.Point → Q.Point)
    (hg : IsSmooth g) : (c.pull g hg).IsRigid where
  fibre a b := congrArg (fun D j => (D j).pull g) (hc.fibre a b)
  iso a b j _ hx := hc.iso a b j _ hx

/-- Parts of rigid chains are rigid. -/
theorem IsRigid.select {p : ℕ} {c : BundleChain P q n} (hc : c.IsRigid)
    (β : Fin (p + 1) → Fin (q + 1)) : (c.select β).IsRigid where
  fibre a b := hc.fibre (β a) (β b)
  iso a b := hc.iso (β a) (β b)

/-- Restrictions of rigid chains are rigid. -/
theorem IsRigid.reindex {c : BundleChain P q n} (hc : c.IsRigid) (θ : Fin (m + 1) →o Fin (n + 1)) :
    (c.reindex θ).IsRigid where
  fibre a b := congrArg (· ∘ θ) (hc.fibre a b)
  iso a b j x hx := by
    have h := c.reindexIso_of_mem θ a b (x := (x.1, x.2, 1))
      (((c.bundle a).reindex θ).generic j (x.1, x.2, 1) hx fun _ => ⟨one_pos, le_rfl⟩)
    have e : unzipPoint θ j (x.1, x.2, 1) = (x.1, x.2, 1) :=
      Prod.ext rfl (Prod.ext rfl (unzipMap_one θ j))
    rw [e] at h
    have h' := hc.iso a b (θ j) x hx
    exact ⟨h.1.trans h'.1, fun t => (congrFun h.2 t).trans (h'.2 t)⟩

end BundleChain

end HigherFusion.Region

end
