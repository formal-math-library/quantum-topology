import Canon.Lemmas.FurtherNotions.AnnularCobordism.Positions

/-!
# Turnbacks generate the endomorphisms of degree zero

An endomorphism of parallel strands in the dotted Temperley–Lieb category that has degree zero is a
combination of composites of caps and cups. Cups move up past caps, so that all caps come first, and
then the innermost caps and cups are turnbacks, which move out past the other caps.

## Main results

* `FoamCat.DottedTL.IsTurned.cap_comp_cup`: a product of turnbacks between a cap and a cup is a
  product of turnbacks.
* `FoamCat.DottedTL.IsFolded.isTurned`: an endomorphism in which all caps come before all cups is a
  product of turnbacks.
-/

noncomputable section

namespace FoamCat.DottedTL

open CategoryTheory FurtherNotions.AnnularCob

variable {k : Type} [CommRing k]

/-- Products of turnbacks. -/
inductive IsTurned (n : ℕ) : (obj k n ⟶ obj k n) → Prop
  /-- The empty product. -/
  | id : IsTurned n (𝟙 _)
  /-- One more turnback. -/
  | cons {m : ℕ} (a b : ℕ) (h₁ : a + DottedTLGen.cap.dom + b = n)
    (h₂ : a + DottedTLGen.cap.cod + b = m) {f : obj k n ⟶ obj k n} (hf : IsTurned n f) :
    IsTurned n (gen .cap a b h₁ h₂ ≫ gen .cup a b h₂ h₁ ≫ f)

/-- One more turnback at a given place. -/
theorem IsTurned.turn {n : ℕ} {f : obj k (n + 2) ⟶ obj k (n + 2)} (hf : IsTurned (n + 2) f)
    (a : ℕ) (h : a ≤ n) : IsTurned (n + 2) (capAt k a n h ≫ cupAt k a n h ≫ f) :=
  hf.cons _ _ _ _

/-- A cap followed by a cup is a product of turnbacks. -/
theorem IsTurned.capAt_cupAt {n : ℕ} (a b : ℕ) (ha : a ≤ n) (hb : b ≤ n) :
    IsTurned (n + 2) (capAt k a n ha ≫ cupAt k b n hb) := by
  rcases le_total a b with hab | hab
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    induction d generalizing a with
    | zero => simpa using (IsTurned.id (k := k) (n := n + 2)).turn a ha
    | succ d ih =>
      have h := (ih (a + 1) (by omega) (by omega)).turn a ha
      rw [reassoc_of% cupAt_capAt_succ (k := k) a n ha (by omega)] at h
      convert h using 3
      omega
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    induction d with
    | zero => simpa using (IsTurned.id (k := k) (n := n + 2)).turn b hb
    | succ d ih =>
      have h := (ih (Nat.le_of_succ_le ha)).turn (b + d + 1) ha
      rwa [reassoc_of% cupAt_succ_capAt (k := k) (b + d) n (Nat.le_of_succ_le ha) ha] at h

/-- A product of turnbacks between a cap and a cup is a product of turnbacks. -/
theorem IsTurned.cap_comp_cup {n : ℕ} {w : obj k n ⟶ obj k n} (hw : IsTurned n w) :
    ∀ (a b : ℕ) (ha : a ≤ n) (hb : b ≤ n),
      IsTurned (n + 2) (capAt k a n ha ≫ w ≫ cupAt k b n hb) := by
  induction hw with
  | id =>
    intro a b ha hb
    rw [Category.id_comp]
    exact capAt_cupAt a b ha hb
  | @cons m c d h₁ h₂ f hf ih =>
    intro a b ha hb
    obtain rfl : n = m + 2 := by simp [DottedTLGen.dom, DottedTLGen.cod] at h₁ h₂; omega
    have hd : d = m - c := by simp [DottedTLGen.cod] at h₂; omega
    have hc : c ≤ m := by simp [DottedTLGen.cod] at h₂; exact (Nat.le_add_right _ _).trans_eq h₂
    rw [show gen .cap c d h₁ h₂ = capAt k c m hc from gen_congr rfl hd _ _ _ _,
      show gen .cup c d h₂ h₁ = cupAt k c m hc from gen_congr rfl hd _ _ _ _, Category.assoc,
      Category.assoc]
    -- a turnback on the left of the cap moves out
    have left : ∀ (a : ℕ) (ha : a + 2 ≤ m + 2), c ≤ a → IsTurned (m + 2 + 2)
        (capAt k (a + 2) (m + 2) ha ≫ capAt k c m hc ≫ cupAt k c m hc ≫ f ≫
          cupAt k b (m + 2) hb) := by
      intro a ha hac
      have h := (ih (a + 2) b ha hb).turn c (Nat.le_add_right_of_le hc)
      rwa [reassoc_of% cupAt_capAt_of_lt (k := k) c a m (Nat.le_add_right_of_le hc) ha hac,
        reassoc_of% capAt_capAt (k := k) c a m (Nat.le_add_right_of_le hc)
            (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ ha)) hac] at h
    obtain hac | rfl | hac : a ≤ c ∨ a = c + 1 ∨ c + 2 ≤ a := by omega
    · have h := (ih a b ha hb).turn (c + 2) (Nat.add_le_add hc (by norm_num))
      rwa [reassoc_of% cupAt_capAt_of_gt (k := k) c a m (Nat.add_le_add hc (by norm_num)) ha hac,
        ← reassoc_of% capAt_capAt (k := k) a c m ha hc hac] at h
    · have h := (left c (Nat.add_le_add hc (by norm_num)) le_rfl).turn (c + 1) ha
      rwa [reassoc_of% cupAt_capAt_succ (k := k) (c + 1) (m + 2) ha
          (Nat.succ_le_of_lt (add_lt_add_of_le_of_lt hc one_lt_two))] at h
    · obtain ⟨a, rfl⟩ : ∃ a', a = a' + 2 := ⟨a - 2, by omega⟩
      exact left a ha (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hac))

/-- Composites of cups. -/
inductive IsCups : ∀ n m : ℕ, (obj k n ⟶ obj k m) → Prop
  /-- No cup. -/
  | id (n : ℕ) : IsCups n n (𝟙 _)
  /-- One more cup. -/
  | cup {n m : ℕ} (a : ℕ) (h : a ≤ n) {f : obj k (n + 2) ⟶ obj k m} (hf : IsCups (n + 2) m f) :
    IsCups n m (cupAt k a n h ≫ f)

/-- Composites of caps and cups in which all caps come first. -/
inductive IsFolded : ∀ n m : ℕ, (obj k n ⟶ obj k m) → Prop
  /-- No cap. -/
  | cups {n m : ℕ} {f : obj k n ⟶ obj k m} (hf : IsCups n m f) : IsFolded n m f
  /-- One more cap. -/
  | cap {n m : ℕ} (a : ℕ) (h : a ≤ n) {f : obj k n ⟶ obj k m} (hf : IsFolded n m f) :
    IsFolded (n + 2) m (capAt k a n h ≫ f)

/-- Composites of cups do not remove strands. -/
theorem IsCups.le {n m : ℕ} {f : obj k n ⟶ obj k m} (hf : IsCups n m f) : n ≤ m := by
  induction hf with
  | id n => exact le_rfl
  | cup a h hf ih => exact Nat.le_of_succ_le (Nat.le_of_succ_le ih)

/-- A morphism to at least as many strands in which all caps come first is a product of turnbacks
followed by cups. -/
theorem IsFolded.exists_isTurned {n m : ℕ} {f : obj k n ⟶ obj k m} (hf : IsFolded n m f)
    (h : n ≤ m) : ∃ w g, IsTurned n w ∧ IsCups n m g ∧ f = w ≫ g := by
  induction hf with
  | cups hf => exact ⟨_, _, .id, hf, (Category.id_comp _).symm⟩
  | @cap n m a ha f hf ih =>
    obtain ⟨w, g, hw, hg, rfl⟩ := ih (Nat.le_of_succ_le (Nat.le_of_succ_le h))
    cases hg with
    | id => omega
    | cup b hb hg => exact ⟨_, _, hw.cap_comp_cup a b ha hb, hg, by simp only [Category.assoc]⟩

/-- An endomorphism in which all caps come first is a product of turnbacks. -/
theorem IsFolded.isTurned {n : ℕ} {f : obj k n ⟶ obj k n} (hf : IsFolded n n f) :
    IsTurned n f := by
  obtain ⟨w, g, hw, hg, rfl⟩ := hf.exists_isTurned le_rfl
  cases hg with
  | id => rwa [Category.comp_id]
  | cup b hb hg => exact absurd hg.le ((lt_add_of_pos_right _ zero_lt_two).not_ge)

/-- A cup below a morphism in which all caps come first moves up past the caps. -/
theorem IsFolded.cup {n m : ℕ} {f : obj k n ⟶ obj k m} (hf : IsFolded n m f) :
    ∀ (l a b : ℕ) (h₁ : a + DottedTLGen.cup.dom + b = l) (h₂ : a + DottedTLGen.cup.cod + b = n),
      ∃ (c : k) (g : _), IsFolded l m g ∧ gen .cup a b h₁ h₂ ≫ f = c • g := by
  induction hf with
  | @cups n m f hf =>
    intro l a b h₁ h₂
    obtain rfl : n = l + 2 := by simp [DottedTLGen.dom, DottedTLGen.cod] at h₁ h₂; omega
    have ha : a ≤ l := by simp [DottedTLGen.dom] at h₁; exact (Nat.le_add_right _ _).trans_eq h₁
    exact ⟨1, _, .cups (hf.cup a ha), by
      rw [one_smul]
      exact congrArg (· ≫ f) (gen_congr rfl (by simp [DottedTLGen.dom] at h₁; omega) _ _ _ _)⟩
  | @cap n m c h f hf ih =>
    intro l a b h₁ h₂
    obtain rfl : n = l := by simp [DottedTLGen.dom, DottedTLGen.cod] at h₁ h₂; omega
    have ha : a ≤ n := by simp [DottedTLGen.dom] at h₁; exact (Nat.le_add_right _ _).trans_eq h₁
    rw [show gen .cup a b h₁ h₂ = cupAt k a n ha from
      gen_congr rfl (by simp [DottedTLGen.dom] at h₁; omega) _ _ _ _]
    obtain hac | rfl | rfl | rfl | hac :
      a + 2 ≤ c ∨ c = a + 1 ∨ a = c ∨ a = c + 1 ∨ c + 2 ≤ a := by omega
    · obtain ⟨c, rfl⟩ : ∃ c', c = c' + 2 := ⟨c - 2, by omega⟩
      obtain ⟨n, rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
      obtain ⟨r, g, hg, e⟩ := ih n a (n - a) (by simp [DottedTLGen.dom]; omega)
        (by simp [DottedTLGen.cod]; omega)
      refine ⟨r, _, hg.cap c (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h)), ?_⟩
      rw [reassoc_of% cupAt_capAt_of_lt (k := k) a c n ha h
          (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hac)), ← Linear.comp_smul, ← e]
      rfl
    · exact ⟨1, f, hf, by rw [one_smul, reassoc_of% cupAt_capAt_succ (k := k) a n ha h]⟩
    · exact ⟨2, f, hf, by
        rw [reassoc_of% cupAt_capAt_self (k := k) a n h, Linear.smul_comp, Category.id_comp]⟩
    · exact ⟨1, f, hf, by rw [one_smul, reassoc_of% cupAt_succ_capAt (k := k) c n h ha]⟩
    · obtain ⟨a, rfl⟩ : ∃ a', a = a' + 2 := ⟨a - 2, by omega⟩
      obtain ⟨n, rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
      obtain ⟨r, g, hg, e⟩ := ih n a (n - a) (by simp [DottedTLGen.dom]; omega)
        (by simp [DottedTLGen.cod]; omega)
      refine ⟨r, _, hg.cap c (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (hac.trans ha))), ?_⟩
      rw [reassoc_of% cupAt_capAt_of_gt (k := k) a c n ha h
          (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hac)), ← Linear.comp_smul, ← e]
      rfl

/-- A generator below a morphism adds its degree. -/
theorem gen_comp_mem_deg {n l m : ℕ} {g : DottedTLGen} {a b : ℕ} (hn : a + g.dom + b = n)
    (hm : a + g.cod + b = l) {f : obj k l ⟶ obj k m} {i j : ℤ}
    (hf : f ∈ Bicategory.Grading.deg (obj k l) (obj k m) i) (h : g.degree + i = j) :
    gen g a b hn hm ≫ f ∈ Bicategory.Grading.deg (obj k n) (obj k m) j := by
  subst h
  have h := Bicategory.Grading.comp_mem (gen_mem_deg k g a b hn hm) hf
  exact h

/-- Composites of caps and cups have degree zero. -/
theorem IsFolded.mem_deg {n m : ℕ} {f : obj k n ⟶ obj k m} (hf : IsFolded n m f) :
    f ∈ Bicategory.Grading.deg (obj k n) (obj k m) 0 := by
  induction hf with
  | cups hf =>
    induction hf with
    | id n => exact Bicategory.Grading.id_mem _
    | cup a h hf ih => exact gen_comp_mem_deg _ _ ih rfl
  | cap a h hf ih => exact gen_comp_mem_deg _ _ ih rfl

/-- Combinations of homogeneous morphisms of positive degrees. -/
def positive (k : Type) [CommRing k] (n m : ℕ) : AddSubgroup (obj k n ⟶ obj k m) :=
  ⨆ j : {j : ℤ // 0 < j}, Bicategory.Grading.deg (obj k n) (obj k m) j

/-- A generator below a morphism of positive degree. -/
theorem gen_comp_mem_positive {n l m : ℕ} {g : DottedTLGen} {a b : ℕ} (hn : a + g.dom + b = n)
    (hm : a + g.cod + b = l) {f : obj k l ⟶ obj k m} (hf : f ∈ positive k l m) :
    gen g a b hn hm ≫ f ∈ positive k n m := by
  have hg : 0 ≤ g.degree := by rcases g with _ | _ | _ <;> simp [DottedTLGen.degree]
  have h : positive k l m ≤ (positive k n m).comap (Preadditive.leftComp _ (gen g a b hn hm)) :=
    iSup_le fun j f hf => AddSubgroup.mem_iSup_of_mem
      (⟨g.degree + j, by have := j.2; omega⟩ : {j : ℤ // 0 < j}) (gen_comp_mem_deg hn hm hf rfl)
  exact h hf

/-- A multiple of a morphism of positive degree. -/
theorem smul_mem_positive {n m : ℕ} (c : k) {f : obj k n ⟶ obj k m} (hf : f ∈ positive k n m) :
    c • f ∈ positive k n m := by
  have h : positive k n m ≤ (positive k n m).comap (DistribSMul.toAddMonoidHom _ c) :=
    iSup_le fun j f hf => AddSubgroup.mem_iSup_of_mem j (ShiftedDottedTL.smul_mem_deg c hf)
  exact h hf

/-- Combinations of composites of caps and cups have degree zero. -/
theorem mem_deg_of_mem_span {n m : ℕ} {f : obj k n ⟶ obj k m}
    (hf : f ∈ Submodule.span k {g | IsFolded n m g}) :
    f ∈ Bicategory.Grading.deg (obj k n) (obj k m) 0 := by
  induction hf using Submodule.span_induction with
  | mem f hf => exact hf.mem_deg
  | zero => exact zero_mem _
  | add f g _ _ hf hg => exact add_mem hf hg
  | smul c f _ hf => exact ShiftedDottedTL.smul_mem_deg c hf

/-- A morphism below combinations of composites of caps and cups. -/
theorem comp_mem_span {n l m : ℕ} (p : obj k n ⟶ obj k l)
    (hp : ∀ g, IsFolded l m g → p ≫ g ∈ Submodule.span k {g | IsFolded n m g})
    {f : obj k l ⟶ obj k m} (hf : f ∈ Submodule.span k {g | IsFolded l m g}) :
    p ≫ f ∈ Submodule.span k {g | IsFolded n m g} := by
  induction hf using Submodule.span_induction with
  | mem f hf => exact hp f hf
  | zero =>
    rw [Limits.comp_zero]
    exact zero_mem _
  | add f g _ _ hf hg =>
    rw [Preadditive.comp_add]
    exact add_mem hf hg
  | smul c f _ hf =>
    rw [Linear.comp_smul]
    exact Submodule.smul_mem _ c hf

/-- Up to morphisms of positive degree, every morphism is a combination of composites of caps and
cups. -/
theorem exists_sub_mem_positive {n m : ℕ} (f : obj k n ⟶ obj k m) :
    ∃ g ∈ Submodule.span k {g | IsFolded n m g}, f - g ∈ positive k n m := by
  induction f using hom_induction with
  | id n => exact ⟨𝟙 _, Submodule.subset_span (.cups (.id n)), by simp⟩
  | zero n m => exact ⟨0, zero_mem _, by simp⟩
  | add n m f g hf hg =>
    obtain ⟨f', hf', hf⟩ := hf
    obtain ⟨g', hg', hg⟩ := hg
    exact ⟨f' + g', add_mem hf' hg', add_sub_add_comm f g f' g' ▸ add_mem hf hg⟩
  | smul n m c f hf =>
    obtain ⟨g, hg, hf⟩ := hf
    exact ⟨c • g, Submodule.smul_mem _ c hg, smul_sub c f g ▸ smul_mem_positive c hf⟩
  | gen n l m g a b hn hl f hf =>
    obtain ⟨f', hf', hf⟩ := hf
    have h := gen_comp_mem_positive hn hl hf
    rw [Preadditive.comp_sub] at h
    rcases g with _ | _ | _
    · refine ⟨0, zero_mem _, ?_⟩
      have h' : gen _ a b hn hl ≫ f' ∈ positive k n m := AddSubgroup.mem_iSup_of_mem
        (⟨2, two_pos⟩ : {j : ℤ // 0 < j}) (gen_comp_mem_deg hn hl (mem_deg_of_mem_span hf') rfl)
      have h := add_mem h h'
      rwa [sub_add_cancel, ← sub_zero (gen _ a b hn hl ≫ f)] at h
    · refine ⟨_, comp_mem_span _ (fun g hg => ?_) hf', h⟩
      obtain ⟨c, g, hg, e⟩ := hg.cup n a b hn hl
      exact e ▸ Submodule.smul_mem _ c (Submodule.subset_span hg)
    · refine ⟨_, comp_mem_span _ (fun g hg => Submodule.subset_span ?_) hf', h⟩
      obtain rfl : n = l + 2 := by simp [DottedTLGen.dom, DottedTLGen.cod] at hn hl; omega
      rw [show gen .cap a b hn hl = capAt k a l (by simp [DottedTLGen.cod] at hl; omega) from
        gen_congr rfl (by simp [DottedTLGen.cod] at hl; omega) _ _ _ _]
      exact hg.cap a _

/-- Morphisms of degree zero are combinations of composites of caps and cups. -/
theorem mem_span_isFolded {n m : ℕ} {f : obj k n ⟶ obj k m}
    (hf : f ∈ Bicategory.Grading.deg (obj k n) (obj k m) 0) :
    f ∈ Submodule.span k {g | IsFolded n m g} := by
  obtain ⟨g, hg, h⟩ := exists_sub_mem_positive f
  have key := (Bicategory.Grading.isInternal (obj k n) (obj k m)).addSubgroup_iSupIndep 0
  have h0 : f - g = 0 := by
    refine (AddSubgroup.disjoint_def.1 key) (sub_mem hf (mem_deg_of_mem_span hg)) ?_
    exact (iSup_le fun j => le_iSup₂_of_le j.1 j.2.ne' le_rfl : positive k n m ≤ _) h
  rwa [sub_eq_zero.1 h0]

/-- Products of turnbacks lie in the algebra that these generate. -/
theorem IsTurned.mem_adjoin {n : ℕ} {f : End (obj k (n + 1))} (hf : IsTurned (n + 1) f) :
    f ∈ Algebra.adjoin k (Set.range (turnback (k := k) (n := n))) := by
  induction hf with
  | id => exact one_mem _
  | @cons m a b h₁ h₂ f hf ih =>
    obtain rfl : m = n - 1 := by simp [DottedTLGen.dom, DottedTLGen.cod] at h₁ h₂; omega
    have h := mul_mem ih (Algebra.subset_adjoin (R := k) (Set.mem_range_self (f := turnback)
      ⟨a, by simp [DottedTLGen.dom] at h₁; omega⟩))
    rw [End.mul_def, turnback, Category.assoc] at h
    convert h using 2
    · exact gen_congr rfl (by simp [DottedTLGen.dom] at h₁ ⊢; omega) _ _ _ _
    · exact congrArg (· ≫ f) (gen_congr rfl (by simp [DottedTLGen.dom] at h₁ ⊢; omega) _ _ _ _)

/-- The turnbacks generate the endomorphisms of degree zero. -/
theorem mem_adjoin_turnback {n : ℕ} {f : End (obj k (n + 1))}
    (hf : f ∈ Bicategory.Grading.deg (obj k (n + 1)) (obj k (n + 1)) 0) :
    f ∈ Algebra.adjoin k (Set.range (turnback (k := k) (n := n))) := by
  have h := mem_span_isFolded hf
  clear hf
  induction h using Submodule.span_induction with
  | mem f hf => exact hf.isTurned.mem_adjoin
  | zero => exact zero_mem _
  | add f g _ _ hf hg => exact add_mem hf hg
  | smul c f _ hf => exact Subalgebra.smul_mem _ hf c

end FoamCat.DottedTL

namespace FoamCat.ShiftedDottedTL

open CategoryTheory

variable {k : Type} [CommRing k] (t : ℤ) (n : ℕ)

/-- The endomorphisms of degree zero as endomorphisms in the dotted Temperley–Lieb category. -/
def endVal : End (obj k t n) →ₐ[k] End (DottedTL.obj k n) where
  toFun f := f.1
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- **The turnbacks generate the endomorphisms of degree zero of parallel strands.** -/
theorem adjoin_turnback :
    Algebra.adjoin k (Set.range (turnback (k := k) (n := n) t)) = ⊤ := by
  refine eq_top_iff.2 fun f _ => ?_
  have h : endVal t (n + 1) f ∈
      (Algebra.adjoin k (Set.range (turnback t))).map (endVal t (n + 1)) := by
    rw [AlgHom.map_adjoin, ← Set.range_comp]
    exact DottedTL.mem_adjoin_turnback (Bicategory.Grading.mem_of_eq (sub_self t) f.2)
  obtain ⟨g, hg, e⟩ := h
  exact (Subtype.ext e : g = f) ▸ hg

end FoamCat.ShiftedDottedTL
