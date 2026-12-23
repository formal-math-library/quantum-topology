/-
The mirror image in a vertical axis of the idempotents of divided powers, block by block.
-/
import Canon.Lemmas.FoamCategories.Invariance.MirrorRelations
import Canon.Lemmas.KacMoody.DivPowIdempotent

/-!
# The mirror image of a block of parallel strands

The mirror image of `U` sends the dot and the crossing on the strands of a block to the dot and
minus the crossing on the strands counted from the other end, in both directions.  So it sends
the idempotent of the block to the one of the flipped nilHecke relations, and the two idempotents
absorb each other (`FoamCat.mirrorBlock_blockIdem_mul_sub_mem`).

* `FoamCat.endMirror`: the mirror image on the 2-endomorphisms of a 1-morphism.
* `FoamCat.mirrorBlock`: the mirror image of a family of blocks.
-/

universe u v w

open CategoryTheory PresentedBicategory KacMoody KLRAlgebra

namespace FoamCat

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c c' : X → I → kˣ}

section Strand

/-- The mirror image of the dot on a strand is the dot on that strand up to relations. -/
theorem mirrorU_strandDot_sub_mem (lam : X) (ε : ℤˣ) (i : I) (u v : List (Letter I)) :
    mirrorU α (strandDot k α lam ε i u v) -
        strandDot k α (-wordAct (act α) (u ++ (ε, i) :: v) lam) ε i v.reverse u.reverse ∈
      idealU α h Q c (-wordAct (act α) (u ++ (ε, i) :: v) lam)
        (v.reverse ++ (ε, i) :: u.reverse) (v.reverse ++ (ε, i) :: u.reverse) := by
  obtain ⟨mu, hmu⟩ : ∃ mu, mu = wordAct (act α) v lam := ⟨_, rfl⟩
  have hb : wordAct (act α) u.reverse (-wordAct (act α) (u ++ (ε, i) :: v) lam) =
      -act α (ε, i) mu := by
    rw [wordAct_append, wordAct_reverse act_mirror, wordAct_cons, hmu]
  have h0 : mirrorU α (strandDot k α mu ε i [] []) -
      strandDot k α (-act α (ε, i) mu) ε i [] [] ∈
        idealU α h Q c (-act α (ε, i) mu) [(ε, i)] [(ε, i)] := by
    rcases Int.units_eq_one_or ε with rfl | rfl
    · simp (disch := simp) [strandDot, mirrorU_gen_dot (-act α (1, i) mu)]
    · refine neg_mem_iff.1 ?_
      convert mem_idealU_of_ext (h := h) (c := c) (Q := Q) (α := α)
        (lam := -act α (-1, i) mu) (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩))) using 1
      simp (disch := simp) [strandDot, mirrorU_gen_dot (-act α (-1, i) mu),
        mirrorU_gen_unit (-act α (-1, i) mu), mirrorU_gen_counit (-act α (-1, i) mu)]
  rw [← hb] at h0
  have h1 := whisk_mem_ideal v.reverse u.reverse h0
  rw [map_sub, ← mirrorCell_whisk, whisk_strandDot_of_eq ε i u v [] [] hmu.symm,
    whisk_strandDot_of_eq ε i v.reverse u.reverse [] [] rfl] at h1
  simpa using h1

/-- The mirror image of the crossing of two strands of one colour is minus that crossing up to
relations. -/
theorem mirrorU_strandCross_add_mem (lam : X) (ε : ℤˣ) (i : I) (u v : List (Letter I)) :
    mirrorU α (strandCross k α lam ε i u v) +
        strandCross k α (-wordAct (act α) (u ++ (ε, i) :: (ε, i) :: v) lam) ε i v.reverse
          u.reverse ∈
      idealU α h Q c (-wordAct (act α) (u ++ (ε, i) :: (ε, i) :: v) lam)
        (v.reverse ++ (ε, i) :: (ε, i) :: u.reverse)
        (v.reverse ++ (ε, i) :: (ε, i) :: u.reverse) := by
  obtain ⟨mu, hmu⟩ : ∃ mu, mu = wordAct (act α) v lam := ⟨_, rfl⟩
  have hb : wordAct (act α) u.reverse (-wordAct (act α) (u ++ (ε, i) :: (ε, i) :: v) lam) =
      -act α (ε, i) (act α (ε, i) mu) := by
    rw [wordAct_append, wordAct_reverse act_mirror, wordAct_cons, wordAct_cons, hmu]
  have h0 : mirrorU α (strandCross k α mu ε i [] []) +
      strandCross k α (-act α (ε, i) (act α (ε, i) mu)) ε i [] [] ∈
        idealU α h Q c (-act α (ε, i) (act α (ε, i) mu)) [(ε, i), (ε, i)] [(ε, i), (ε, i)] := by
    obtain ⟨M, hM⟩ : ∃ M, M = -act α (ε, i) (act α (ε, i) mu) := ⟨_, rfl⟩
    rw [← hM]
    rcases Int.units_eq_one_or ε with rfl | rfl
    · simp (disch := (rw [hM]; simp)) [strandCross, mirrorU_gen_cross M]
    · convert mem_idealU_of_ext (h := h) (c := c) (Q := Q) (α := α)
        (lam := M) (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, i, rfl, rfl, rfl⟩)))) using 1
      simp (disch := (rw [hM]; simp)) [strandCross, mirrorU_gen_cross M, mirrorU_gen_unit M,
        mirrorU_gen_counit M]
      abel
  rw [← hb] at h0
  have h1 := whisk_mem_ideal v.reverse u.reverse h0
  rw [map_add, ← mirrorCell_whisk, whisk_strandCross_of_eq ε i u v [] [] hmu.symm,
    whisk_strandCross_of_eq ε i v.reverse u.reverse [] [] rfl] at h1
  simpa using h1

end Strand

/-- Two spans of diagrams whose sum is a relation give opposite 2-endomorphisms. -/
theorem toEnd_eq_neg_of_add_mem {Y : Type*} {L : Type*} {G : Type*} {actY : L → Y → Y}
    {reg : G → Y} {dom cod : G → List L} {R : Y → List L → List L → Set (PreCell k L G)}
    {a b : PresentedBicategory k actY reg dom cod R} (g : a ⟶ b) {m n : PreCell k L G}
    (hm : m ∈ cells k actY reg dom cod a.as g.1 g.1)
    (hn : n ∈ cells k actY reg dom cod a.as g.1 g.1)
    (h : m + n ∈ ideal k actY reg dom cod R a.as g.1 g.1) : toEnd g m = -toEnd g n :=
  eq_neg_of_add_eq_zero_left ((toEnd_add g hm hn).symm.trans (toEnd_eq_zero_of_mem g h))

variable (hm : IsMirror k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
  (relU α h Q c) (relU α h Q c') Neg.neg (mirrorGen α) (mirrorSign k))

section EndMirror

variable {a b : PresentedBicategory k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
  (relU α h Q c)}

/-- The mirror image on the 2-endomorphisms of a 1-morphism. -/
noncomputable def endMirror (f : a ⟶ b) :
    End f →+* End (reverseHom (R' := relU α h Q c') hm.act_neg f) where
  toFun x := hm.homMap x
  map_one' := hm.homMap_id f
  map_mul' x y := hm.homMap_comp y x
  map_zero' := map_zero hm.homMap
  map_add' := map_add hm.homMap

/-- The mirror image of the class of a diagram is the class of the mirrored diagram. -/
theorem endMirror_toEnd (f : a ⟶ b) {m : PreCell k (Letter I) (Gen I X (LeftGen I X))}
    (hmem : m ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
      a.as f.1 f.1) :
    endMirror hm f (toEnd f m) = toEnd (reverseHom hm.act_neg f) (mirrorU α m) := by
  rw [toEnd_of_mem f hmem]
  exact (toEnd_of_mem (reverseHom (R' := relU α h Q c') hm.act_neg f)
    (hm.mem_cells_of_eq (congrArg Neg.neg f.2) hmem)).symm

variable (f : a ⟶ b) (ε : ℤˣ) (i : I) (m : ℕ) (hf : f.1 = List.replicate m (ε, i))
include hf

/-- The word of the mirror image of a block. -/
theorem reverseHom_val_replicate :
    (reverseHom (R' := relU α h Q c') hm.act_neg f).1 =
      [] ++ List.replicate m (ε, i) ++ [] := by
  simp [reverseHom, hf]

/-- The mirror image of a dot on the strand `r` of a block is the dot on the strand `m - 1 - r`. -/
theorem endMirror_blockDot {r : ℕ} (hr : r < m) :
    endMirror hm f (blockDot f ε i [] [] m r) =
      blockDot (reverseHom hm.act_neg f) ε i [] [] m (m - 1 - r) := by
  have hf' : f.1 = [] ++ List.replicate m (ε, i) ++ [] := by simpa using hf
  have hmem := strandDot_mem_of_eq f ε i [] [] m hf' hr
  rw [blockDot, endMirror_toEnd hm f hmem, blockDot]
  refine toEnd_eq_of_sub_mem _ (hm.mem_cells_of_eq (congrArg Neg.neg f.2) hmem) ?_
  have h1 := mirrorU_strandDot_sub_mem (α := α) (h := h) (Q := Q) (c := c') a.as ε i
    ([] ++ List.replicate r (ε, i)) (List.replicate (m - 1 - r) (ε, i) ++ [])
  have e : ([] : List (Letter I)) ++ List.replicate r (ε, i) ++
      (ε, i) :: (List.replicate (m - 1 - r) (ε, i) ++ []) = f.1 := by
    rw [replicate_append_cons_append _ _ _ hr, hf']
  have e' : (List.replicate (m - 1 - r) (ε, i) ++ ([] : List (Letter I))).reverse ++
      (ε, i) :: ([] ++ List.replicate r (ε, i)).reverse = f.1.reverse := by
    rw [← e]
    simp
  rw [e', e, f.2] at h1
  simpa [reverseHom, show m - 1 - (m - 1 - r) = r by omega] using h1

/-- The mirror image of a crossing at `r` is minus the crossing at `m - 2 - r`. -/
theorem endMirror_blockCross {r : ℕ} (hr : r + 1 < m) :
    endMirror hm f (blockCross f ε i [] [] m r) =
      -blockCross (reverseHom hm.act_neg f) ε i [] [] m (m - 2 - r) := by
  have hf' : f.1 = [] ++ List.replicate m (ε, i) ++ [] := by simpa using hf
  have hmem := strandCross_mem_of_eq f ε i [] [] m hf' hr
  have hmem' := strandCross_mem_of_eq (reverseHom (R' := relU α h Q c') hm.act_neg f) ε i [] [] m
    (reverseHom_val_replicate hm f ε i m hf) (r := m - 2 - r) (by omega)
  rw [blockCross, endMirror_toEnd hm f hmem, blockCross]
  refine toEnd_eq_neg_of_add_mem _ (hm.mem_cells_of_eq (congrArg Neg.neg f.2) hmem) hmem' ?_
  have h1 := mirrorU_strandCross_add_mem (α := α) (h := h) (Q := Q) (c := c') a.as ε i
    ([] ++ List.replicate r (ε, i)) (List.replicate (m - 2 - r) (ε, i) ++ [])
  have e : ([] : List (Letter I)) ++ List.replicate r (ε, i) ++
      (ε, i) :: (ε, i) :: (List.replicate (m - 2 - r) (ε, i) ++ []) = f.1 := by
    rw [replicate_append_cons_cons_append _ _ _ hr, hf']
  have e' : (List.replicate (m - 2 - r) (ε, i) ++ ([] : List (Letter I))).reverse ++
      (ε, i) :: (ε, i) :: ([] ++ List.replicate r (ε, i)).reverse = f.1.reverse := by
    rw [← e]
    simp
  rw [e', e, f.2] at h1
  simpa [reverseHom, show m - 2 - (m - 2 - r) = r by omega] using h1

end EndMirror

/-- A ring homomorphism carries the staircase of dots and the longest product of crossings to
those of the images. -/
theorem ringHom_nilStair_mul_nilLong {A B : Type*} [Semiring A] [Semiring B] (F : A →+* B)
    (X T : ℕ → A) (n : ℕ) :
    F (nilStair X n * nilLong T n) =
      nilStair (fun r => F (X r)) n * nilLong (fun r => F (T r)) n := by
  have hD : ∀ j, F (nilDots X j) = nilDots (fun r => F (X r)) j := fun j => by
    induction j with
    | zero => simp
    | succ j ih => rw [nilDots_succ, nilDots_succ, map_mul, ih]
  have hC : ∀ j, F (nilCyc T j) = nilCyc (fun r => F (T r)) j := fun j => by
    induction j with
    | zero => simp
    | succ j ih => rw [nilCyc_succ, nilCyc_succ, map_mul, ih]
  induction n with
  | zero => simp
  | succ n ih =>
    have hS : ∀ m, F (nilStair X m) = nilStair (fun r => F (X r)) m := fun m => by
      induction m with
      | zero => simp
      | succ m ih => rw [nilStair_succ, nilStair_succ, map_mul, ih, hD]
    have hL : ∀ m, F (nilLong T m) = nilLong (fun r => F (T r)) m := fun m => by
      induction m with
      | zero => simp
      | succ m ih => rw [nilLong_succ, nilLong_succ, map_mul, ih, hC]
    rw [map_mul, hS, hL]

/-- The idempotents of the two numberings of the strands of a block absorb each other. -/
theorem block_absorb {a b : PresentedBicategory k (act α) (Gen.reg leftReg)
    (Gen.dom leftDom) (Gen.cod leftCod) (relU α h Q c)} (f : a ⟶ b) (ε : ℤˣ) (i : I) (m : ℕ)
    (hf : f.1 = List.replicate m (ε, i)) (hQ0 : Q i i = 0) {e e' : End f}
    (he : e = (if ε = 1 then (1 : k) else (-1) ^ m.choose 2) •
      (nilStair (blockDot f ε i [] [] m) m * nilLong (blockCross f ε i [] [] m) m))
    (he' : e' = (if ε = 1 then (1 : k) else (-1) ^ m.choose 2) •
      (nilStair (fun r => blockDot f ε i [] [] m (m - 1 - r)) m *
        nilLong (fun r => -blockCross f ε i [] [] m (m - 2 - r)) m)) :
    e * e' = e ∧ e' * e = e' := by
  have hR : ∀ lam x y, coreRel k α Q lam x y ⊆ relU α h Q c lam x y :=
    fun _ _ _ => Set.subset_union_left
  have hsign : ∀ (Y T : ℕ → End f), (-1 : k) ^ m.choose 2 • (nilStair Y m * nilLong T m) =
      nilStair Y m * nilLong (fun r => -T r) m := fun Y T => by
    rw [neg_one_pow_smul, nilLong_neg, ← mul_assoc, ← mul_assoc,
      ((Commute.neg_one_left (nilStair Y m)).pow_left _).eq]
  rcases Int.units_eq_one_or ε with rfl | rfl
  · have hN := isNilHecke_blockUp f i [] [] m Q hR hQ0 (hf.trans (List.append_nil _).symm)
    rw [if_pos rfl, one_smul] at he he'
    subst he he'
    exact ⟨hN.stair_mul_long_mul_flip, hN.flip_mul_stair_mul_long⟩
  · obtain ⟨A, hA⟩ := a
    obtain ⟨B, hB⟩ := b
    have hwt : A = wtUp α i B m := by
      have h1 : wordAct (act α) f.1 A = B := f.2
      rw [hf] at h1
      have h2 : ∀ (n : ℕ) (x : X), wordAct (act α) (List.replicate n ((-1 : ℤˣ), i)) x =
          x - n • α i := by
        intro n x
        induction n with
        | zero => simp
        | succ n ih => rw [List.replicate_succ, wordAct_cons, ih, act_neg_one, succ_nsmul]; abel
      rw [wtUp_eq, ← h1, h2]
      abel
    subst hwt
    obtain rfl : f = Fb α leftReg leftDom leftCod (relU α h Q c) i B m :=
      Subtype.ext (hf.trans (Fb_val ..).symm)
    have hN := isNilHecke_Fb (regEx := leftReg) (domEx := leftDom) (codEx := leftCod) Q hR i B m hQ0
    rw [if_neg (by decide), hsign] at he he'
    subst he he'
    exact ⟨hN.stair_mul_long_mul_flip, hN.flip_mul_stair_mul_long⟩

/-- The mirror images of the diagrams of a family of blocks, each placed on its block. -/
def mirrorBlock (α : I → X) (A : X → ℤˣ → I → ℕ → List (Letter I) → List (Letter I) →
      PreCell k (Letter I) (Gen I X (LeftGen I X))) :
    X → ℤˣ → I → ℕ → List (Letter I) → List (Letter I) →
      PreCell k (Letter I) (Gen I X (LeftGen I X)) :=
  fun lam ε i m u v => mirrorU α
    (A (-wordAct (act α) (u ++ List.replicate m (ε, i) ++ v) lam) ε i m v.reverse u.reverse)

include hm in
/-- The mirror images of a family of blocks form a family. -/
theorem isBlockFamily_mirrorBlock {A : X → ℤˣ → I → ℕ → List (Letter I) → List (Letter I) →
      PreCell k (Letter I) (Gen I X (LeftGen I X))}
    (hA : IsBlockFamily α leftReg leftDom leftCod A) :
    IsBlockFamily α leftReg leftDom leftCod (mirrorBlock α A) where
  mem_cells lam ε i m u v := by
    have e : v.reverse ++ List.replicate m (ε, i) ++ u.reverse =
        (u ++ List.replicate m (ε, i) ++ v).reverse := by simp
    have h1 := hm.mem_cells_of_eq (b := lam) (by rw [e, wordAct_reverse act_mirror, neg_neg])
      (hA.mem_cells (-wordAct (act α) (u ++ List.replicate m (ε, i) ++ v) lam) ε i m v.reverse
        u.reverse)
    simpa [mirrorBlock] using h1
  whisk_eq := by
    intro lam mu ε i m u' v' u v hv
    subst hv
    have e : wordAct (act α) u'.reverse
        (-wordAct (act α) (u' ++ u ++ List.replicate m (ε, i) ++ (v ++ v')) lam) =
          -wordAct (act α) (u ++ List.replicate m (ε, i) ++ v) (wordAct (act α) v' lam) := by
      rw [show u' ++ u ++ List.replicate m (ε, i) ++ (v ++ v') =
        u' ++ ((u ++ List.replicate m (ε, i) ++ v) ++ v') by simp, wordAct_append,
        wordAct_reverse act_mirror, wordAct_append]
    have h1 := hA.whisk_eq ε i m v'.reverse u'.reverse v.reverse u.reverse e
    simp only [mirrorBlock, List.reverse_append, ← h1, mirrorCell_whisk, List.reverse_reverse]

include hm in
/-- The idempotent of a block and the mirror image of that of the mirrored block absorb each
other up to relations. -/
theorem mirrorBlock_blockIdem_mul_sub_mem (hQ0 : ∀ i, Q i i = 0) (mu : X) (ε : ℤˣ) (i : I)
    (m : ℕ) :
    mirrorBlock α (blockIdem k α) mu ε i m [] [] * blockIdem k α mu ε i m [] [] -
          blockIdem k α mu ε i m [] [] ∈
        idealU α h Q c' mu (List.replicate m (ε, i)) (List.replicate m (ε, i)) ∧
      blockIdem k α mu ε i m [] [] * mirrorBlock α (blockIdem k α) mu ε i m [] [] -
          mirrorBlock α (blockIdem k α) mu ε i m [] [] ∈
        idealU α h Q c' mu (List.replicate m (ε, i)) (List.replicate m (ε, i)) := by
  obtain ⟨a₀, ha₀⟩ : ∃ a₀, a₀ = -wordAct (act α) (List.replicate m (ε, i)) mu := ⟨_, rfl⟩
  have hμ : -wordAct (act α) (List.replicate m (ε, i)) a₀ = mu := by
    have := wordAct_reverse (act_mirror (α := α)) (List.replicate m (ε, i)) mu
    rw [List.reverse_replicate] at this
    rw [ha₀, this, neg_neg]
  let f : (PresentedBicategory.mk a₀ : PresentedBicategory k (act α) (Gen.reg leftReg)
      (Gen.dom leftDom) (Gen.cod leftCod) (relU α h Q c)) ⟶
        PresentedBicategory.mk (wordAct (act α) (List.replicate m (ε, i)) a₀) :=
    homMk (List.replicate m (ε, i)) rfl
  obtain ⟨g, hg⟩ : ∃ g, g = reverseHom (R' := relU α h Q c') hm.act_neg f := ⟨_, rfl⟩
  have hf : f.1 = [] ++ List.replicate m (ε, i) ++ [] := by simp [f]
  have hg1 : g.1 = [] ++ List.replicate m (ε, i) ++ [] := by
    subst hg; exact reverseHom_val_replicate hm f ε i m rfl
  have hB := blockIdem_mem_of_eq g ε i [] [] m hg1
  have hM := hm.mem_cells_of_eq (congrArg Neg.neg f.2) (blockIdem_mem_of_eq f ε i [] [] m hf)
  have hE : toEnd g (mirrorU α (blockIdem k α a₀ ε i m [] [])) =
      (if ε = 1 then (1 : k) else (-1) ^ m.choose 2) •
        (nilStair (fun r => blockDot g ε i [] [] m (m - 1 - r)) m *
          nilLong (fun r => -blockCross g ε i [] [] m (m - 2 - r)) m) := by
    subst hg
    have hlin : ∀ (r : k) (x : End f), endMirror hm f (r • x) = r • endMirror hm f x :=
      fun r x => map_smul hm.homMap r x
    rw [← endMirror_toEnd hm f (blockIdem_mem_of_eq f ε i [] [] m hf),
      toEnd_blockIdem f ε i [] [] m hf, hlin, ringHom_nilStair_mul_nilLong,
      nilStair_congr fun r hr => endMirror_blockDot hm f ε i m rfl (by omega : r < m),
      nilLong_congr fun r hr => endMirror_blockCross hm f ε i m rfl hr]
  obtain ⟨h1, h2⟩ := block_absorb g ε i m (by simpa using hg1) (hQ0 i)
    (toEnd_blockIdem g ε i [] [] m hg1) hE
  have key : ∀ x y : PreCell k (Letter I) (Gen I X (LeftGen I X)),
      x ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) (-wordAct (act α)
        (List.replicate m (ε, i)) a₀) g.1 g.1 →
      y ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) (-wordAct (act α)
        (List.replicate m (ε, i)) a₀) g.1 g.1 →
      toEnd g y * toEnd g x = toEnd g y →
      x * y - y ∈ idealU α h Q c' (-wordAct (act α) (List.replicate m (ε, i)) a₀) g.1 g.1 :=
    fun x y hx hy e => sub_mem_ideal_of_toEnd_eq g (mul_mem_cells hx hy) hy
      ((toEnd_mul g hx hy).trans e)
  have hg2 : g.1 = List.replicate m (ε, i) := by simpa using hg1
  have hM' : mirrorU α (blockIdem k α a₀ ε i m [] []) ∈ cells k (act α) (Gen.reg leftReg)
      (Gen.dom leftDom) (Gen.cod leftCod) (-wordAct (act α) (List.replicate m (ε, i)) a₀)
        g.1 g.1 := by
    simpa [hg1, f] using hM
  have r1 := key _ _ hM' hB h1
  have r2 := key _ _ hB hM' h2
  rw [hg2, hμ] at r1 r2
  simp only [mirrorBlock, List.reverse_nil, List.nil_append, List.append_nil, ← ha₀]
  exact ⟨r1, r2⟩

end FoamCat
