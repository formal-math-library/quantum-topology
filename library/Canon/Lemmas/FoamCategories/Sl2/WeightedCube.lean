/-
Cups and caps of a closed web in the model of foams, from those of the moves.
-/
import Canon.Lemmas.FoamCategories.Sl2.ColouringCube
import Canon.Lemmas.FoamCategories.Sl2.CupPairing
import Canon.Lemmas.FoamCategories.Sl2.ModelEnds
import Canon.FoamCategories.Sl2.FoamTwoCategory

/-!
# Cups and caps of closed webs

A move is weighted when two foams between its sides act colouring by colouring by scalars whose
products are, up to one sign, the weights of the circle it removes.  If all moves are weighted,
every closed web over an increasing sequence of zeros and twos has a cup and a cap of degree
minus the number of circles that act so, colouring by colouring: the cups with dots then give a
basis of the foams from the empty web.

## Main definitions

* `FoamCat.Sl2.IsWeightedMove`: weighted moves.
* `FoamCat.Sl2.HasCupCap`: a cup and a cap with the weights of the circles.

## Main results

* `FoamCat.Sl2.HasCupCap.move`: weights along a move.
* `FoamCat.Sl2.exists_hasCupCap`: cups and caps of closed webs, from weighted moves.
-/

noncomputable section

open PresentedBicategory

namespace FoamCat.Sl2

variable {m : ℕ} {K : Type*} [Field K]

/-- The weight of the pigment `true` in a cup: the inverse of the difference of the variables. -/
def circleWeight (x : Bool → K) : K :=
  (x true - x false)⁻¹

/-- A move is weighted for `e`: foams both ways of degree minus the number of circles removed act
on each colouring by scalars whose product is a sign times the weight of the circle. -/
def IsWeightedMove (x : Bool → K) {μ : Labels m} {mid mid' : List (Rung m)} {c : Bool}
    (e : MoveEquiv μ mid mid' c) : Prop :=
  ∃ (f g : Cell m) (F G : List (Colouring m) → K) (ε : ℤˣ),
    f ∈ foamCells (some μ) mid' mid ∧ f ∈ degreePart (-(circleCount c : ℤ)) ∧
    g ∈ foamCells (some μ) mid mid' ∧ g ∈ degreePart (-(circleCount c : ℤ)) ∧
    ∀ L M (hM : HasLabels M μ),
      (∀ s' : ColouredPaths mid' L M,
        pathOp ℤ (Colouring.genOp x) f (Finsupp.single s'.1 1) =
          ∑ t, F ((e L M hM).symm (t, s')).1 •
            Finsupp.single ((e L M hM).symm (t, s')).1 1) ∧
      ∀ s : ColouredPaths mid L M,
        pathOp ℤ (Colouring.genOp x) g (Finsupp.single s.1 1) =
            G s.1 • Finsupp.single (e L M hM s).2.1 1 ∧
          F s.1 * G s.1 = ((ε : ℤ) : K) * cupWeight (circleWeight x) (e L M hM s).1

/-- The closed web `w` has a cup and a cap of degree `-n` with the weights of `φ`. -/
def HasCupCap (x : Bool → K) (ℓ : Labels m) (w : List (Rung m)) {n : ℕ}
    (φ : LadderColourings ℓ w ≃ (Fin n → Bool)) : Prop :=
  ∃ (u v : Cell m) (U V : LadderColourings ℓ w → K) (ε : ℤˣ),
    u ∈ foamCells (some ℓ) [] w ∧ u ∈ degreePart (-(n : ℤ)) ∧
    v ∈ foamCells (some ℓ) w [] ∧ v ∈ degreePart (-(n : ℤ)) ∧
    pathOp ℤ (Colouring.genOp x) u (Finsupp.single [baseColouring ℓ] 1) =
      ∑ t, U (φ.symm t) • Finsupp.single (φ.symm t).1 1 ∧
    ∀ s, pathOp ℤ (Colouring.genOp x) v (Finsupp.single s.1 1) =
        V s • Finsupp.single [baseColouring ℓ] 1 ∧
      U s * V s = ((ε : ℤ) : K) * cupWeight (circleWeight x) (φ s)

variable {x : Bool → K} {ℓ : Labels m} {μ : Labels m} {u v mid mid' : List (Rung m)} {c : Bool}

/-- The empty web has the trivial cup and cap. -/
theorem hasCupCap_nilCube (x : Bool → K) (ℓ : Labels m) : HasCupCap x ℓ [] (nilCube ℓ) := by
  refine ⟨1, 1, fun _ => 1, fun _ => 1, 1, one_mem_cells _ _, one_mem_homogeneousPart,
    one_mem_cells _ _, one_mem_homogeneousPart, ?_, fun s => ⟨?_, ?_⟩⟩
  · rw [pathOp_one, LinearMap.id_apply, Fintype.sum_unique, one_smul]
    rfl
  · have hs : s.1 = [baseColouring ℓ] :=
      congrArg Subtype.val ((nilCube ℓ).symm_apply_apply s).symm
    rw [pathOp_one, LinearMap.id_apply, hs, one_smul]
  · simp [cupWeight]

/-- The labels of a split colouring: the outer parts around the middle one. -/
theorem append_append_val {M N L R : Colouring m} {w₁ w₂ w₃ : List (Fin (m - 1) × Bool × ℕ)}
    (a : Between Colouring.rungStep w₁ L M) (b : Between Colouring.rungStep w₂ M N)
    (d : Between Colouring.rungStep w₃ N R) :
    ((a.append b).append d).1 = a.1.dropLast ++ b.1 ++ d.1.tail := by
  rw [Between.append_val, Between.append_val]
  conv_lhs => rw [← d.cons_tail]
  have hb : b.1 ≠ [] := by
    obtain ⟨h, t, e⟩ := b.2.1.exists_cons
    simp [e]
  rw [List.dropLast_append_of_ne_nil hb]
  conv_rhs => rw [← b.dropLast_append]
  simp [List.append_assoc]

/-- A foam of the middle acts on a split colouring in its middle part. -/
theorem pathOp_whisk_split {f : Cell m} {M N : Colouring m}
    (a : ColouredPaths u (baseColouring ℓ) M) (b : ColouredPaths mid M N)
    (d : ColouredPaths v N (baseColouring ℓ)) :
    pathOp ℤ (Colouring.genOp x) (whisk ℤ u v f)
        (Finsupp.single ((a.append b).append d).1 1) =
      embed K a.1.dropLast d.1.tail
        (pathOp ℤ (Colouring.genOp x) f (Finsupp.single b.1 1)) := by
  have hu : a.1.dropLast.length = u.length := by
    simp [List.length_dropLast, a.2.1.length_eq]
  have hv : d.1.tail.length = v.length := by
    simp [List.length_tail, d.2.1.length_eq]
  rw [append_append_val, ← embed_single a.1.dropLast d.1.tail b.1 (1 : K)]
  exact DFunLike.congr_fun (pathOp_whisk_comp_embed (K := K) (Colouring.genOp x) u v hu hv f) _

/-- The middle of a colouring before a move: the list of its colourings there. -/
def middlePart (u mid : List (Rung m)) (s : List (Colouring m)) : List (Colouring m) :=
  (s.drop u.length).take (mid.length + 1)

/-- The middle part of a split colouring. -/
theorem middlePart_split {M N : Colouring m} (a : ColouredPaths u (baseColouring ℓ) M)
    (b : ColouredPaths mid M N) (d : ColouredPaths v N (baseColouring ℓ)) :
    middlePart u mid ((a.append b).append d).1 = b.1 := by
  have hu : a.1.dropLast.length = u.length := by
    simp [List.length_dropLast, a.2.1.length_eq]
  have hb : b.1.length = mid.length + 1 := by simpa using b.2.1.length_eq
  rw [append_append_val, middlePart, List.append_assoc, List.drop_left' hu, List.take_left' hb]

/-- **Weights along a move.** -/
theorem HasCupCap.move {n : ℕ} (h02 : ∀ j, ℓ j = 0 ∨ ℓ j = 2)
    (hv : wordAct Rung.act v (some ℓ) = some μ) {e : MoveEquiv μ mid mid' c}
    (he : IsWeightedMove x e) {φ : LadderColourings ℓ (u ++ mid' ++ v) ≃ (Fin n → Bool)}
    (hφ : HasCupCap x ℓ (u ++ mid' ++ v) φ) :
    HasCupCap x ℓ (u ++ mid ++ v) (moveCube h02 hv e φ) := by
  obtain ⟨f, g, F, G, ε, hf, hfd, hg, hgd, hfg⟩ := he
  obtain ⟨cu, cv, U, V, ε', hcu, hcud, hcv, hcvd, hU, hV⟩ := hφ
  rw [← hv] at hf hg
  have hdeg : (-(n : ℤ) + -(circleCount c : ℤ)) = -((circleCount c + n : ℕ) : ℤ) := by
    push_cast
    ring
  refine ⟨cu * whisk ℤ u v f, whisk ℤ u v g * cv,
    fun s => U (moveColourings h02 hv e s).2 * F (middlePart u mid s.1),
    fun s => G (middlePart u mid s.1) * V (moveColourings h02 hv e s).2, ε * ε',
    mul_mem_cells hcu (whisk_mem_cells u v hf),
    mem_homogeneousPart_of_eq (mul_mem_homogeneousPart hcud (whisk_mem_homogeneousPart u v hfd))
      hdeg,
    mul_mem_cells (whisk_mem_cells u v hg) hcv,
    mem_homogeneousPart_of_eq (mul_mem_homogeneousPart (whisk_mem_homogeneousPart u v hgd) hcvd)
      (by rw [← hdeg, add_comm]), ?_, fun s => ⟨?_, ?_⟩⟩
  · -- the cup
    have key : ∀ s' : LadderColourings ℓ (u ++ mid' ++ v),
        pathOp ℤ (Colouring.genOp x) (whisk ℤ u v f) (Finsupp.single s'.1 1) =
          ∑ t, F (middlePart u mid ((moveColourings h02 hv e).symm (t, s')).1) •
            Finsupp.single ((moveColourings h02 hv e).symm (t, s')).1 1 := by
      intro s'
      obtain ⟨M, N, a, b', d, hs'⟩ := exists_split (splitWords u mid' v s')
      have hs'' : s'.1 = ((a.append b').append d).1 := congrArg Subtype.val hs'
      have hN : HasLabels N μ := hasLabels_of_between d (hasLabels_baseColouring h02) hv
      have hinv : ∀ t, ((moveColourings h02 hv e).symm (t, s')).1 =
          ((a.append ((e M N hN).symm (t, b'))).append d).1 := by
        intro t
        have h : moveColourings h02 hv e
            ((splitWords u mid v).symm ((a.append ((e M N hN).symm (t, b'))).append d)) =
              (t, s') := by
          simp only [moveColourings, Equiv.trans_apply, Equiv.apply_symm_apply,
            Between.replaceEquiv_append, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply]
          rw [← hs', Equiv.symm_apply_apply]
        rw [← h, Equiv.symm_apply_apply]
        rfl
      rw [hs'', pathOp_whisk_split, (hfg M N hN).1 b', map_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [map_smul, embed_single, hinv, middlePart_split, append_append_val]
    rw [pathOp_mul, LinearMap.comp_apply, hU, map_sum]
    simp only [map_smul, key, Finset.smul_sum, smul_smul]
    rw [← Equiv.sum_comp (Fin.appendEquiv (circleCount c) n), Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun t' _ => Finset.sum_congr rfl fun t _ => ?_
    have h : (moveCube h02 hv e φ).symm (Fin.appendEquiv (circleCount c) n (t, t')) =
        (moveColourings h02 hv e).symm (t, φ.symm t') := by
      simp [moveCube]
    rw [h, Equiv.apply_symm_apply]
  · -- the cap
    obtain ⟨M, N, hN, a, b, d, hs, -, hs'⟩ := exists_split_moveColourings h02 hv e s
    have hs₁ : s.1 = ((a.append b).append d).1 := congrArg Subtype.val hs
    have hs₂ : (moveColourings h02 hv e s).2.1 = ((a.append (e M N hN b).2).append d).1 :=
      congrArg Subtype.val hs'
    rw [pathOp_mul, LinearMap.comp_apply, hs₁, pathOp_whisk_split, ((hfg M N hN).2 b).1, map_smul,
      embed_single, ← append_append_val, ← hs₂, map_smul, (hV _).1, smul_smul]
    show _ = (G (middlePart u mid s.1) * _) • _
    simp only [hs₁, middlePart_split]
  · obtain ⟨M, N, hN, a, b, d, hs, hT, -⟩ := exists_split_moveColourings h02 hv e s
    have hs₁ : s.1 = ((a.append b).append d).1 := congrArg Subtype.val hs
    have happ : moveCube h02 hv e φ s =
        Fin.append (e M N hN b).1 (φ (moveColourings h02 hv e s).2) := by
      rw [← hT]
      simp [moveCube, Fin.appendEquiv]
    have h1 := ((hfg M N hN).2 b).2
    have h2 := (hV (moveColourings h02 hv e s).2).2
    have hmid : middlePart u mid s.1 = b.1 := by rw [hs₁, middlePart_split]
    show U _ * F (middlePart u mid s.1) * (G (middlePart u mid s.1) * V _) = _
    rw [hmid, happ, cupWeight, Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right, Units.val_mul, Int.cast_mul]
    rw [cupWeight] at h1 h2
    linear_combination (U (moveColourings h02 hv e s).2 * V (moveColourings h02 hv e s).2) * h1 +
      ((ε : ℤ) : K) * (∏ i, dotValue (circleWeight x) ((e M N hN b).1 i)) * h2

/-- **Cups and caps of closed webs**, when every move is weighted. -/
theorem exists_hasCupCap (h02 : ∀ j, ℓ j = 0 ∨ ℓ j = 2) (hmono : Monotone ℓ)
    (hmoves : ∀ {μ : Labels m} {mid mid' : List (Rung m)} {c : Bool},
      LadderMove μ mid mid' c → ∃ e : MoveEquiv μ mid mid' c, IsMiddleRead e ∧ IsWeightedMove x e)
    {w : List (Rung m)} (hw : wordAct Rung.act w (some ℓ) = some ℓ) :
    ∃ (n : ℕ) (φ : LadderColourings ℓ w ≃ (Fin n → Bool)),
      IsCube ℓ w φ ∧ HasCupCap x ℓ w φ := by
  refine closed_ladder_induction h02 hmono
    (P := fun w => ∃ (n : ℕ) (φ : LadderColourings ℓ w ≃ (Fin n → Bool)),
      IsCube ℓ w φ ∧ HasCupCap x ℓ w φ)
    ⟨0, nilCube ℓ, isCube_nilCube h02, hasCupCap_nilCube x ℓ⟩ ?_ hw
  intro p mid mid' q μ c hq hm hclosed hclosed' ⟨n, φ, hφ, hφ'⟩
  obtain ⟨e, he, he'⟩ := hmoves hm
  exact ⟨_, moveCube h02 hq e φ, hφ.move h02 hq hm he hclosed hclosed', hφ'.move h02 hq he'⟩

end FoamCat.Sl2
