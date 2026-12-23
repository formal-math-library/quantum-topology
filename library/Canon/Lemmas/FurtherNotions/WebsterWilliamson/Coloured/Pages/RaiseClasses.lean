import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Pages.StrandClasses
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.LetterSquareDown

/-!
# The map of a positive letter in terms of classes

The map of a positive letter contains the direct image for a closed substack. Let this direct image
be the product of two classes: the differences of the classes of the other indices in the old strand
on the left and of the index on the right, and a combination of the powers of the class of the index
on the right. Then the map has the highest coefficient of this combination as its value, up to a
sign.

## Main results

* `WebsterWilliamson.Web.Move.raise_eq_of_push_eq`: the value of the map.
-/

open MvPolynomial

noncomputable section

universe w

namespace WebsterWilliamson

open QuotientStack

variable {N : ℕ}

namespace QuotientStack.FlagTheory

variable {k R : Type} [CommRing k] [CommRing R] (T : FlagTheory.{w} k R) (W : Web N)
  [Finite W.Vertex] [Finite W.Edge] (x : W.Edge) (p : Fin N)

/-- The highest coefficient of a combination of powers. -/
theorem splitImage_sum {n : ℕ} (hn : n = W.strandSize x p) (h : n - 1 < n)
    (y : Fin n → T.H (W.stack k)) : T.splitImage W x p (∑ i : Fin n,
      (T.mul (W.isSplit_fromSplitOff x p).character ^ (i : ℕ))
        (T.pull (W.isSplit_fromSplitOff x p).isSmooth (y i))) = y ⟨n - 1, h⟩ := by
  subst hn
  rw [← powerSum_apply]
  exact coefficient_powerSum ..

theorem splitImage_pow {i : ℕ} (hi : i < W.strandSize x p) (y : T.H (W.stack k)) :
    T.splitImage W x p ((T.mul (W.isSplit_fromSplitOff x p).character ^ i)
      (T.pull (W.isSplit_fromSplitOff x p).isSmooth y)) =
        if i = W.strandSize x p - 1 then y else 0 := by
  have h := T.splitImage_sum W x p rfl (Nat.sub_lt (W.strandSize_pos x p) one_pos)
    (Pi.single ⟨i, hi⟩ y)
  rw [Finset.sum_eq_single_of_mem ⟨i, hi⟩ (Finset.mem_univ _) fun j _ hj ↦ by
    rw [Pi.single_eq_of_ne hj, map_zero, map_zero], Pi.single_eq_same] at h
  rw [h, Pi.single_apply]
  exact if_congr (Fin.ext_iff.trans eq_comm) rfl rfl

end QuotientStack.FlagTheory

namespace Web.Move

variable {W W' : Web N} (m : W.Move W')

/-- The index merges with its old strand, and the strands on the left merge. -/
abbrev flagSource : m.flagWeb.Hom W :=
  m.source.comp (m.web.fromFlagsAt {m.leftEdge})

/-- The web in which the index is split off the edge on the right. -/
abbrev rightWeb : Web N :=
  W.splitOff m.rightEdge m.index

theorem rightWeb_edge_leftEdge : m.rightWeb.edge m.leftEdge = W.edge m.leftEdge :=
  W.splitEdge_of_ne _ _ m.left_ne_right'

theorem strandSize_rightEdge :
    m.leftWeb.strandSize m.rightEdge m.index = W.strandSize m.rightEdge m.index := by
  have h : m.leftWeb.edge m.rightEdge = W.edge m.rightEdge :=
    W.splitEdge_of_ne _ _ m.left_ne_right'.symm
  exact congrArg Finset.card (Finset.filter_congr fun i _ ↦ by rw [h])

/-- The index merges with its strand on the left. -/
def toRightWeb : m.web.Hom m.rightWeb where
  vertex := id
  edge := id
  left_vertex _ := rfl
  right_vertex _ := rfl
  vertex_eq _ _ _ := id
  edge_eq x i j h := by
    obtain rfl | hx := eq_or_ne x m.rightEdge
    · refine (W.splitEdge_self_eq_iff _ _).2 (((m.leftWeb.splitEdge_self_eq_iff _ _).1 h).imp_right
        fun h ↦ ⟨h.1, h.2.1, W.edge_eq_of_splitEdge _ _ h.2.2⟩)
    · have h' := W.splitEdge_of_ne m.rightEdge m.index hx
      exact (congrFun h' i).trans ((m.source.edge_eq x i j h).trans (congrFun h' j).symm)

/-- The same map after the strands on the left are split. -/
def flagToRightWeb : m.flagWeb.Hom (m.rightWeb.flagsAt {m.leftEdge}) where
  vertex := id
  edge := id
  left_vertex _ := rfl
  right_vertex _ := rfl
  vertex_eq _ _ _ := id
  edge_eq x i j h := by
    obtain rfl | hx := eq_or_ne x m.leftEdge
    · have h₁ : m.flagWeb.edge m.leftEdge = id := flagsAt_edge_of_mem (Set.mem_singleton _)
      exact congrArg _ ((congrFun h₁ i).symm.trans (h.trans (congrFun h₁ j)))
    · have h' : (m.rightWeb.flagsAt {m.leftEdge}).edge x = m.rightWeb.edge x :=
        flagsAt_edge_of_notMem (W := m.rightWeb) (s := {m.leftEdge}) hx
      rw [h']
      exact m.toRightWeb.edge_eq x i j ((m.web.fromFlagsAt _).edge_eq x i j h)

variable {k R : Type} [Field k] [CommRing R]

theorem isSmooth_flagSource : (m.flagSource.map k).IsSmooth :=
  m.flagSource.isSmooth_map k Function.injective_id fun _ _ _ ↦ id

theorem isSmooth_toRightWeb : (m.toRightWeb.map k).IsSmooth :=
  m.toRightWeb.isSmooth_map k Function.injective_id fun _ _ _ ↦ id

theorem isSmooth_flagToRightWeb : (m.flagToRightWeb.map k).IsSmooth :=
  m.flagToRightWeb.isSmooth_map k Function.injective_id fun _ _ _ ↦ id

variable {T : FlagTheory.{w} k R} (I : T.PivotImage) [Finite W.Vertex] [Finite W.Edge]

omit I in
/-- The highest coefficients for both edges, for a power of the class of the index on the left. -/
theorem splitImage_pow_toRightWeb {a : ℕ} (ha : a < W.strandSize m.leftEdge m.index)
    (u : T.H (m.rightWeb.stack k)) :
    T.splitImage W m.leftEdge m.index (T.splitImage m.leftWeb m.rightEdge m.index
      ((T.mul (m.web.strandCharacter k m.leftEdge m.index m.pivot.eq_of_left) ^ a)
        (T.pull m.isSmooth_toRightWeb u))) =
      if a = W.strandSize m.leftEdge m.index - 1 then T.splitImage W m.rightEdge m.index u
        else 0 := by
  let hl := W.isSplit_fromSplitOff m.leftEdge m.index
  let χ := m.web.strandCharacter k m.leftEdge m.index m.pivot.eq_of_left
  have hs : (m.source.map k).IsSmooth :=
    m.source.isSmooth_map k Function.injective_id fun _ _ _ ↦ id
  have hs' : (W.fromSplitOff m.rightEdge m.index).comp m.toRightWeb = m.source := rfl
  rw [← T.splitImage_pow W m.leftEdge m.index ha]
  refine congrArg _ (T.splitImage_map (f := (T.mul χ ^ a) ∘ₗ T.pull m.isSmooth_toRightWeb)
    (g := (T.mul hl.character ^ a) ∘ₗ T.pull hl.isSmooth) m.strandSize_rightEdge.symm (fun y ↦ ?_)
      (fun y ↦ ?_) u)
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, T.pull_mul_pow _ (χ := χ) fun _ _ _ _ ↦ rfl]
    exact congrArg _ ((T.pull_pull_of_eq _ _ hs ((Hom.map_comp ..).trans (congrArg _ hs')) _).trans
      (T.pull_pull_of_eq _ _ hs (Hom.map_comp ..) _).symm)
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, T.pull_mul _
      (χ := (m.leftWeb.isSplit_fromSplitOff m.rightEdge m.index).character) fun _ _ _ _ ↦ rfl]
    exact LinearMap.congr_fun ((T.commute _ _).pow_left a).eq _

/-- **The map of a positive letter** in terms of classes. -/
theorem raise_eq_of_push_eq {y : T.H (W'.stack k)}
    {z : Fin (m.leftWeb.strandSize m.rightEdge m.index) → T.H (W.stack k)} {S : Finset (Fin N)}
    (hS : ∀ i, i ∈ S ↔ i ≠ m.index ∧ W.edge m.leftEdge i = W.edge m.leftEdge m.index)
    (h : I.push m.flagPivot m.injective_edge_flagPivot (T.pull m.isSmooth_flagTarget y) =
      T.eval (Pivot.coordinate m.injective_edge_flagPivot k)
        (∏ i ∈ S, (X (some i) - X none)) (∑ i : Fin _,
          T.eval (Pivot.coordinate m.injective_edge_flagPivot k) (X none ^ (i : ℕ))
            (T.pull m.isSmooth_flagSource (z i)))) :
    m.raise I y = (-1 : R) ^ S.card •
      z ⟨_, Nat.sub_lt (m.leftWeb.strandSize_pos m.rightEdge m.index) one_pos⟩ := by
  obtain hR | hR := subsingleton_or_nontrivial R
  · have := Module.subsingleton R (T.H (W.stack k))
    exact Subsingleton.elim _ _
  have := Fintype.ofFinite W.Edge
  let χ := Pivot.coordinate m.injective_edge_flagPivot k
  let t := (W.isSplit_fromSplitOff m.rightEdge m.index).character (k := k)
  let g := m.toRightWeb.comp (m.web.fromFlagsAt {m.leftEdge})
  have hg : (g.map k).IsSmooth := g.isSmooth_map k Function.injective_id fun _ _ _ ↦ id
  let w : T.H (m.rightWeb.stack k) := ∑ i : Fin _, (T.mul t ^ (i : ℕ))
    (T.pull (W.isSplit_fromSplitOff m.rightEdge m.index).isSmooth (z i))
  have hw : (∑ i : Fin _, T.eval χ (X none ^ (i : ℕ)) (T.pull m.isSmooth_flagSource (z i))) =
      T.pull hg w := by
    have hs : (W.fromSplitOff m.rightEdge m.index).comp g = m.flagSource := rfl
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [T.pull_mul_pow hg (χ := χ none) fun _ _ _ _ ↦ rfl, map_pow, T.eval_X]
    exact congrArg _ (T.pull_pull_of_eq _ _ _ ((Hom.map_comp ..).trans (congrArg _ hs)) _).symm
  choose C hC using fun b ↦ I.exists_pull_eq m.rightWeb m.leftEdge m.index w b
  have hn : m.rightWeb.strandSize m.leftEdge m.index = W.strandSize m.leftEdge m.index :=
    congrArg Finset.card (Finset.filter_congr fun i _ ↦ by rw [m.rightWeb_edge_leftEdge])
  have hC' : C (W.strandSize m.leftEdge m.index) = w := by
    have h₀ := m.rightWeb.coeff_strandPolynomial m.leftEdge m.index R
    have h₁ := hC (W.strandSize m.leftEdge m.index)
    rw [hn] at h₀
    rw [h₀, map_one, Module.End.one_apply] at h₁
    exact (FlagTheory.constantTerm_pull (W := m.rightWeb) m.leftEdge _).symm.trans
      ((congrArg _ h₁).trans (FlagTheory.constantTerm_pull (W := m.rightWeb) m.leftEdge _))
  let Q : Polynomial (MvPolynomial (Fin N) R) := ∏ i ∈ S, (Polynomial.X - Polynomial.C (X i))
  have hQ (i : ℕ) : T.eval χ (rename some (Q.coeff i)) (T.pull hg w) =
      ∑ b ∈ Finset.Icc (i + 1) (W.strandSize m.leftEdge m.index),
        (T.mul (χ (some m.index)) ^ (b - (i + 1))) (T.pull hg (C b)) := by
    have hg' (u) : T.pull m.isSmooth_flagToRightWeb (T.pull
        (m.rightWeb.isSmooth_fromFlagsAt {m.leftEdge} k) u) = T.pull hg u :=
      T.pull_pull_of_eq _ _ _ (Hom.map_comp ..) u
    rw [m.rightWeb.coeff_prod_eq_sum m.leftEdge m.index R (m.rightWeb_edge_leftEdge.symm ▸ hS), hn,
      map_sum, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [map_mul, map_pow, rename_X, map_mul, map_pow, T.eval_X, Module.End.mul_apply, ← hg', ← hg',
      hC, T.pull_eval m.isSmooth_flagToRightWeb (χ := χ)
        (χ' := m.rightWeb.edgeCharacter k m.leftEdge) (σ := some) fun _ _ _ _ _ ↦ rfl]
  have hE : T.eval χ (∏ i ∈ S, (X (some i) - X none)) (T.pull hg w) = (-1 : R) ^ S.card •
      ∑ i ∈ Finset.range (Q.natDegree + 1), (T.mul (χ none) ^ i)
        (T.eval χ (rename some (Q.coeff i)) (T.pull hg w)) := by
    have h : (∏ i ∈ S, (X (some i) - X none) : MvPolynomial (Option (Fin N)) R) =
        (-1 : R) ^ S.card • Q.eval₂ (rename some).toRingHom (X none) := by
      rw [Polynomial.eval₂_finsetProd, Algebra.smul_def, map_pow, map_neg, map_one,
        ← Finset.prod_neg]
      simp
    rw [h, map_smul, LinearMap.smul_apply, Polynomial.eval₂_eq_sum_range, map_sum,
      LinearMap.sum_apply]
    refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [mul_comm, map_mul, map_pow, T.eval_X]
    rfl
  have hx (i a : ℕ) (c) : T.constantTerm m.web m.leftEdge
      ((T.mul (χ none) ^ i) ((T.mul (χ (some m.index)) ^ a) (T.pull hg c))) =
        (T.mul (m.web.strandCharacter k m.leftEdge m.index m.pivot.eq_of_left) ^ a)
          (T.pull m.isSmooth_toRightWeb ((T.mul t ^ i) c)) := by
    have hg' (u) : T.pull (m.web.isSmooth_fromFlagsAt {m.leftEdge} k)
        (T.pull m.isSmooth_toRightWeb u) = T.pull hg u :=
      T.pull_pull_of_eq _ _ _ (Hom.map_comp ..) u
    refine .trans (congrArg _ ?_) (FlagTheory.constantTerm_pull (W := m.web) m.leftEdge _)
    refine .trans ?_ (T.pull_mul_pow (m.web.isSmooth_fromFlagsAt {m.leftEdge} k)
      (χ := χ (some m.index)) (fun _ _ _ _ ↦ rfl) a _).symm
    rw [hg', T.pull_mul_pow hg (χ := χ none) fun _ _ _ _ ↦ rfl]
    exact LinearMap.congr_fun ((T.commute _ _).pow_pow i a).eq _
  have key : m.raise I y = T.splitImage W m.leftEdge m.index (T.splitImage m.leftWeb m.rightEdge
      m.index (T.constantTerm m.web m.leftEdge (I.push m.flagPivot m.injective_edge_flagPivot
        (T.pull m.isSmooth_flagTarget y)))) := rfl
  rw [key, h, hw, hE]
  simp only [hQ, map_smul, map_sum, hx]
  have h₀ := W.strandSize_pos m.leftEdge m.index
  rw [Finset.sum_eq_single_of_mem 0 (by simp) fun i _ hi ↦ Finset.sum_eq_zero fun b hb ↦ ?_,
    Finset.sum_eq_single_of_mem _ (Finset.mem_Icc.2 ⟨h₀, le_rfl⟩) fun b hb hb' ↦ ?_]
  · rw [m.splitImage_pow_toRightWeb (by omega), if_pos (by omega), hC', pow_zero,
      Module.End.one_apply]
    exact congrArg _ (T.splitImage_sum W m.rightEdge m.index m.strandSize_rightEdge _ z)
  all_goals
    rw [Finset.mem_Icc] at hb
    rw [m.splitImage_pow_toRightWeb (by omega), if_neg (by omega)]

end Web.Move

end WebsterWilliamson
