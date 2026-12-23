import Canon.Lemmas.SSet.HomSpaceTwoCocycles
import Mathlib.AlgebraicTopology.Quasicategory.Basic
import Mathlib.Data.Set.Card
import Mathlib.Order.Preorder.Finite

/-!
# The simplicial set of `2`-cocycles with values in `Bool` is a quasi-category

The simplicial set `HigherCat.twoCocycles` of normalised `2`-cocycles with values in `Bool` has a
filler for every inner horn. A map from a horn `Λ[m, i]` is a function on the triangles of the
horn (`HigherCat.hornVal`), and a filler is a cocycle of the `m`-simplex with these values on the
triangles of the horn (`HigherCat.exists_filler_of_cochain`).

* For `m = 2` every triangle of the horn is degenerate, and the cochain `0` fills it.
* For `m = 3` the horn misses one triangle, which gets the sum of the values on the other three
  faces (`HigherCat.exists_filler_three`).
* For `m ≥ 4` the horn contains every triangle, and every non-degenerate tetrahedron except, for
  `m = 4`, the face opposite to the vertex `i`; the cocycle condition on that face is the sum of
  the conditions on the other four faces of the `4`-simplex
  (`HigherCat.TwoCochain.coboundary_coboundary`, `HigherCat.exists_filler_ge_four`).

## Main result

* `HigherCat.quasicategory_twoCocycles`: the simplicial set of cocycles is a quasi-category.
-/

open CategoryTheory Simplicial Opposite SSet

namespace HigherCat

/-- Naturality, read on values: the value on a triangle `σ` of the image of a simplex `y` is the
value on the non-degenerate triangle of the image of the face `σ` of `y`. -/
theorem twoCocycles_app_apply {Y : SSet.{0}} (f : Y ⟶ (twoCocycles : SSet.{0})) {n : ℕ}
    (y : Y _⦋n⦌) (σ : Fin 3 →o Fin (n + 1)) :
    ((f.app _ y).1 : TwoCochain n).1 σ =
      ((f.app _ (Y.map (SimplexCategory.mkHom σ).op y)).1 : TwoCochain 2).1 OrderHom.id := by
  rw [NatTrans.naturality_apply f (SimplexCategory.mkHom σ).op y]
  rfl

section Horn

variable {m : ℕ} {i : Fin (m + 1)} (σ₀ : (Λ[m, i] : SSet.{0}) ⟶ (twoCocycles : SSet.{0}))

open Classical in
/-- The value of a map from a horn to the cocycles on a triangle of the simplex: its value at the
triangle when the triangle lies in the horn, and `false` otherwise. -/
noncomputable def hornVal (τ : Fin 3 →o Fin (m + 1)) : Bool :=
  if h : stdSimplex.objMk τ ∈ (Λ[m, i] : (Δ[m] : SSet.{0}).Subcomplex).obj (op ⦋2⦌) then
    ((σ₀.app (op ⦋2⦌) ⟨stdSimplex.objMk τ, h⟩).1 : TwoCochain 2).1 OrderHom.id
  else false

/-- The cochain of the image of a simplex of the horn, in terms of `hornVal`. -/
theorem app_mk_apply {k : ℕ} (ρ : Fin (k + 1) →o Fin (m + 1))
    (h : stdSimplex.objMk ρ ∈ (Λ[m, i] : (Δ[m] : SSet.{0}).Subcomplex).obj (op ⦋k⦌))
    (τ : Fin 3 →o Fin (k + 1)) :
    ((σ₀.app (op ⦋k⦌) ⟨stdSimplex.objMk ρ, h⟩).1 : TwoCochain k).1 τ =
      hornVal σ₀ (ρ.comp τ) := by
  have h' : stdSimplex.objMk (ρ.comp τ) ∈
      (Λ[m, i] : (Δ[m] : SSet.{0}).Subcomplex).obj (op ⦋2⦌) :=
    (Λ[m, i] : (Δ[m] : SSet.{0}).Subcomplex).map (SimplexCategory.mkHom τ).op h
  refine (twoCocycles_app_apply σ₀
    (⟨stdSimplex.objMk ρ, h⟩ : (Λ[m, i] : SSet.{0}) _⦋k⦌) τ).trans ?_
  rw [hornVal, dif_pos h']
  rfl

/-- `hornVal` vanishes on degenerate triangles. -/
theorem hornVal_eq_false_of_not_injective (τ : Fin 3 →o Fin (m + 1))
    (hτ : ¬ Function.Injective τ) : hornVal σ₀ τ = false := by
  by_cases h : stdSimplex.objMk τ ∈ (Λ[m, i] : (Δ[m] : SSet.{0}).Subcomplex).obj (op ⦋2⦌)
  · have key : ∃ a : Fin 2, τ a.castSucc = τ a.succ := by
      by_contra h'
      rw [not_exists] at h'
      apply hτ
      have hs : StrictMono τ := by
        refine Fin.strictMono_iff_lt_succ.2 fun a => ?_
        exact lt_of_le_of_ne (τ.monotone (Fin.castSucc_lt_succ (i := a)).le) (h' a)
      exact hs.injective
    obtain ⟨a, ha⟩ := key
    let g : Fin 3 →o Fin 3 :=
      (Fin.succAboveOrderEmb a.succ).toOrderHom.comp (Fin.predAboveOrderHom a)
    have hg : ¬ Function.Injective g := fun hinj => by
      have := Fintype.card_le_of_injective _ (Function.Injective.of_comp
        (f := (Fin.succAboveOrderEmb a.succ)) (g := Fin.predAboveOrderHom a) hinj)
      simp at this
    have hτg : τ.comp g = τ := by
      refine OrderHom.ext _ _ (funext fun x => ?_)
      change τ (g x) = τ x
      fin_cases a <;> fin_cases x <;> first | rfl | exact ha
    have e := app_mk_apply σ₀ τ h g
    rw [hτg] at e
    rw [← e]
    exact ((σ₀.app (op ⦋2⦌) ⟨stdSimplex.objMk τ, h⟩).1 : TwoCochain 2).2 g hg
  · rw [hornVal, dif_neg h]

/-- The cocycle condition of `hornVal` on the tetrahedra of the horn. -/
theorem coboundary_hornVal (ρ : Fin 4 →o Fin (m + 1))
    (h : stdSimplex.objMk ρ ∈ (Λ[m, i] : (Δ[m] : SSet.{0}).Subcomplex).obj (op ⦋3⦌)) :
    ((hornVal σ₀ (ρ.comp (Fin.succAboveOrderEmb 0).toOrderHom) ^^
        hornVal σ₀ (ρ.comp (Fin.succAboveOrderEmb 1).toOrderHom)) ^^
      (hornVal σ₀ (ρ.comp (Fin.succAboveOrderEmb 2).toOrderHom) ^^
        hornVal σ₀ (ρ.comp (Fin.succAboveOrderEmb 3).toOrderHom))) = false := by
  rw [← app_mk_apply σ₀ ρ h, ← app_mk_apply σ₀ ρ h, ← app_mk_apply σ₀ ρ h,
    ← app_mk_apply σ₀ ρ h]
  exact (σ₀.app (op ⦋3⦌) ⟨stdSimplex.objMk ρ, h⟩).2 OrderHom.id

end Horn

/-- A cocycle of the simplex that agrees with a map from a horn on the triangles of the horn
fills the horn. -/
theorem exists_filler_of_cochain {n : ℕ} {i : Fin (n + 3)}
    (σ₀ : (Λ[n + 2, i] : SSet.{0}) ⟶ (twoCocycles : SSet.{0})) (c : TwoCochain (n + 2))
    (hc : ∀ τ : Fin 3 →o Fin (n + 3),
      stdSimplex.objMk τ ∈ (Λ[n + 2, i] : (Δ[n + 2] : SSet.{0}).Subcomplex).obj (op ⦋2⦌) →
        c.1 τ = hornVal σ₀ τ)
    (hcoc : ∀ ρ : Fin 4 →o Fin (n + 3), c.coboundary ρ = false) :
    ∃ σ : (twoCocycles : SSet.{0}) _⦋n + 2⦌, ∀ (j) (h : j ≠ i),
      (twoCocycles : SSet.{0}).δ j σ = σ₀.app _ (horn.face i j h) := by
  refine ⟨⟨c, hcoc⟩, fun j h => ?_⟩
  have hmem : stdSimplex.objMk (Fin.succAboveOrderEmb j).toOrderHom ∈
      (Λ[n + 2, i] : (Δ[n + 2] : SSet.{0}).Subcomplex).obj (op ⦋n + 1⦌) :=
    (objEquiv_symm_δ_mem_horn_iff j i).2 h
  have hface : horn.face i j h =
      (⟨stdSimplex.objMk (Fin.succAboveOrderEmb j).toOrderHom, hmem⟩ :
        (Λ[n + 2, i] : SSet.{0}) _⦋n + 1⦌) :=
    Subtype.ext (SSet.yonedaEquiv_map (SimplexCategory.δ j))
  refine Subtype.ext (Subtype.ext (funext fun τ => ?_))
  rw [hface]
  refine Eq.trans ?_ (app_mk_apply σ₀ _ hmem τ).symm
  exact hc _ ((Λ[n + 2, i] : (Δ[n + 2] : SSet.{0}).Subcomplex).map
    (SimplexCategory.mkHom τ).op hmem)

/-- A sum in which every term occurs twice vanishes. -/
theorem xor_pairs_eq_false : ∀ x00 x01 x02 x03 x11 x12 x13 x22 x23 x33 : Bool,
    ((((x00 ^^ x01) ^^ (x02 ^^ x03)) ^^ ((x00 ^^ x11) ^^ (x12 ^^ x13))) ^^
      (((x01 ^^ x11) ^^ (x22 ^^ x23)) ^^
        (((x02 ^^ x12) ^^ (x22 ^^ x33)) ^^ ((x03 ^^ x13) ^^ (x23 ^^ x33))))) = false := by
  decide

/-- The coboundaries of a cochain on the five tetrahedra of the `4`-simplex add up to zero. -/
theorem TwoCochain.coboundary_coboundary (c : TwoCochain 4) :
    ((c.coboundary (Fin.succAboveOrderEmb 0).toOrderHom ^^
        c.coboundary (Fin.succAboveOrderEmb 1).toOrderHom) ^^
      (c.coboundary (Fin.succAboveOrderEmb 2).toOrderHom ^^
        (c.coboundary (Fin.succAboveOrderEmb 3).toOrderHom ^^
          c.coboundary (Fin.succAboveOrderEmb 4).toOrderHom))) = false := by
  have e : ∀ (j : Fin 5) (k : Fin 4) (j' : Fin 5) (k' : Fin 4),
      (∀ x : Fin 3, (Fin.succAboveOrderEmb j) ((Fin.succAboveOrderEmb k) x) =
        (Fin.succAboveOrderEmb j') ((Fin.succAboveOrderEmb k') x)) →
      c.1 ((Fin.succAboveOrderEmb j).toOrderHom.comp (Fin.succAboveOrderEmb k).toOrderHom) =
        c.1 ((Fin.succAboveOrderEmb j').toOrderHom.comp (Fin.succAboveOrderEmb k').toOrderHom) :=
    fun j k j' k' h => congrArg c.1 (OrderHom.ext _ _ (funext h))
  unfold TwoCochain.coboundary
  rw [e 1 0 0 0 (by decide), e 2 0 0 1 (by decide), e 3 0 0 2 (by decide), e 4 0 0 3 (by decide),
    e 2 1 1 1 (by decide), e 3 1 1 2 (by decide), e 4 1 1 3 (by decide), e 3 2 2 2 (by decide),
    e 4 2 2 3 (by decide), e 4 3 3 3 (by decide)]
  exact xor_pairs_eq_false _ _ _ _ _ _ _ _ _ _

/-- The cochain `hornVal` fills a horn once its coboundary vanishes on the non-degenerate
tetrahedra outside the horn. -/
theorem exists_filler_hornVal {n : ℕ} {i : Fin (n + 3)}
    (σ₀ : (Λ[n + 2, i] : SSet.{0}) ⟶ (twoCocycles : SSet.{0}))
    (H : ∀ ρ : Fin 4 →o Fin (n + 3), Function.Injective ρ →
      stdSimplex.objMk ρ ∉ (Λ[n + 2, i] : (Δ[n + 2] : SSet.{0}).Subcomplex).obj (op ⦋3⦌) →
      TwoCochain.coboundary (n := n + 2)
        ⟨hornVal σ₀, hornVal_eq_false_of_not_injective σ₀⟩ ρ = false) :
    ∃ σ : (twoCocycles : SSet.{0}) _⦋n + 2⦌, ∀ (j) (h : j ≠ i),
      (twoCocycles : SSet.{0}).δ j σ = σ₀.app _ (horn.face i j h) :=
  exists_filler_of_cochain σ₀ ⟨hornVal σ₀, hornVal_eq_false_of_not_injective σ₀⟩
    (fun _ _ => rfl) fun ρ => by
      by_cases hinj : Function.Injective ρ
      · by_cases hmem : stdSimplex.objMk ρ ∈
            (Λ[n + 2, i] : (Δ[n + 2] : SSet.{0}).Subcomplex).obj (op ⦋3⦌)
        · exact coboundary_hornVal σ₀ ρ hmem
        · exact H ρ hinj hmem
      · exact TwoCochain.coboundary_eq_false_of_not_injective _ ρ hinj

/-- A horn of a simplex of dimension at least `5` contains every non-degenerate tetrahedron. -/
theorem eq_zero_of_notMem_horn {n : ℕ} {i : Fin (n + 5)} (ρ : Fin 4 →o Fin (n + 5))
    (hinj : Function.Injective ρ)
    (hmem : stdSimplex.objMk ρ ∉ (Λ[n + 4, i] : (Δ[n + 4] : SSet.{0}).Subcomplex).obj (op ⦋3⦌)) :
    n = 0 := by
  have hu : Set.range ρ ∪ {i} = Set.univ := not_not.1 hmem
  have hcard : (Set.range ρ).ncard = 4 := by
    rw [Set.ncard_range_of_injective hinj, Nat.card_fin]
  have h1 := Set.ncard_union_le (Set.range ρ) {i}
  rw [hu, Set.ncard_univ, Nat.card_fin, hcard, Set.ncard_singleton] at h1
  omega

/-- The non-degenerate tetrahedron outside a horn of the `4`-simplex is its missing face. -/
theorem eq_succAbove_of_notMem_horn {i : Fin 5} (ρ : Fin 4 →o Fin 5)
    (hinj : Function.Injective ρ)
    (hmem : stdSimplex.objMk ρ ∉ (Λ[4, i] : (Δ[4] : SSet.{0}).Subcomplex).obj (op ⦋3⦌)) :
    ρ = (Fin.succAboveOrderEmb i).toOrderHom := by
  have hu : Set.range ρ ∪ {i} = Set.univ := not_not.1 hmem
  have hcard : (Set.range ρ).ncard = 4 := by
    rw [Set.ncard_range_of_injective hinj, Nat.card_fin]
  have hi : i ∉ Set.range ρ := fun hi => by
    have h1 : Set.range ρ ∪ {i} = Set.range ρ :=
      Set.union_eq_left.2 (Set.singleton_subset_iff.2 hi)
    rw [h1] at hu
    have h2 := congrArg Set.ncard hu
    rw [hcard, Set.ncard_univ, Nat.card_fin] at h2
    omega
  have hr : Set.range ρ = Set.range (Fin.succAboveOrderEmb i).toOrderHom := by
    rw [show Set.range (Fin.succAboveOrderEmb i).toOrderHom = {i}ᶜ from
      Fin.range_succAboveOrderEmb i]
    ext k
    constructor
    · intro hk hki
      exact hi (Set.mem_singleton_iff.1 hki ▸ hk)
    · intro hk
      have : k ∈ Set.range ρ ∪ {i} := hu ▸ Set.mem_univ k
      exact this.resolve_right hk
  exact (OrderHom.range_eq_iff hinj (Fin.succAboveOrderEmb i).injective).1 hr

open Classical in
/-- Horns of the `3`-simplex: the missing face gets the sum of the values on the other three
faces. -/
theorem exists_filler_three {i : Fin 4}
    (σ₀ : (Λ[3, i] : SSet.{0}) ⟶ (twoCocycles : SSet.{0})) :
    ∃ σ : (twoCocycles : SSet.{0}) _⦋3⦌, ∀ (j) (h : j ≠ i),
      (twoCocycles : SSet.{0}).δ j σ = σ₀.app _ (horn.face i j h) := by
  obtain ⟨S, hS⟩ : ∃ S : Bool, S =
      ((hornVal σ₀ (Fin.succAboveOrderEmb 0).toOrderHom ^^
          hornVal σ₀ (Fin.succAboveOrderEmb 1).toOrderHom) ^^
        (hornVal σ₀ (Fin.succAboveOrderEmb 2).toOrderHom ^^
          hornVal σ₀ (Fin.succAboveOrderEmb 3).toOrderHom)) := ⟨_, rfl⟩
  let c : TwoCochain 3 :=
    ⟨fun τ => if stdSimplex.objMk τ ∈ (Λ[3, i] : (Δ[3] : SSet.{0}).Subcomplex).obj (op ⦋2⦌)
        then hornVal σ₀ τ else (if Function.Injective τ then S else false), fun τ hτ => by
      by_cases h : stdSimplex.objMk τ ∈ (Λ[3, i] : (Δ[3] : SSet.{0}).Subcomplex).obj (op ⦋2⦌)
      · exact (if_pos h).trans (hornVal_eq_false_of_not_injective σ₀ τ hτ)
      · exact (if_neg h).trans (if_neg hτ)⟩
  have hc : ∀ j : Fin 4, c.1 (Fin.succAboveOrderEmb j).toOrderHom =
      if j = i then S else hornVal σ₀ (Fin.succAboveOrderEmb j).toOrderHom := fun j => by
    by_cases hj : j = i
    · rw [if_pos hj]
      exact (if_neg ((objEquiv_symm_δ_notMem_horn_iff j i).2 hj)).trans
        (if_pos (Fin.succAboveOrderEmb j).injective)
    · rw [if_neg hj]
      exact if_pos ((objEquiv_symm_δ_mem_horn_iff j i).2 hj)
  have hi : hornVal σ₀ (Fin.succAboveOrderEmb i).toOrderHom = false :=
    dif_neg ((objEquiv_symm_δ_notMem_horn_iff i i).2 rfl)
  refine exists_filler_of_cochain σ₀ c (fun τ h => if_pos h) fun ρ => ?_
  by_cases hinj : Function.Injective ρ
  · obtain rfl := OrderHom.eq_id_of_injective ρ hinj
    change ((c.1 (Fin.succAboveOrderEmb 0).toOrderHom ^^
        c.1 (Fin.succAboveOrderEmb 1).toOrderHom) ^^
      (c.1 (Fin.succAboveOrderEmb 2).toOrderHom ^^
        c.1 (Fin.succAboveOrderEmb 3).toOrderHom)) = false
    rw [hc 0, hc 1, hc 2, hc 3]
    obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
      fin_cases i <;> simp
    all_goals
      generalize hornVal σ₀ (Fin.succAboveOrderEmb 0).toOrderHom = a0 at hS hi ⊢
      generalize hornVal σ₀ (Fin.succAboveOrderEmb 1).toOrderHom = a1 at hS hi ⊢
      generalize hornVal σ₀ (Fin.succAboveOrderEmb 2).toOrderHom = a2 at hS hi ⊢
      generalize hornVal σ₀ (Fin.succAboveOrderEmb 3).toOrderHom = a3 at hS hi ⊢
      subst hS
      cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;>
        first | rfl | exact absurd hi (by decide)
  · exact TwoCochain.coboundary_eq_false_of_not_injective c ρ hinj

/-- Horns of the `4`-simplex and of larger simplices: the horn contains every triangle, and the
cocycle condition on the missing tetrahedron of a horn of the `4`-simplex is the sum of the
conditions on the other four. -/
theorem exists_filler_ge_four {n : ℕ} {i : Fin (n + 5)}
    (σ₀ : (Λ[n + 4, i] : SSet.{0}) ⟶ (twoCocycles : SSet.{0})) :
    ∃ σ : (twoCocycles : SSet.{0}) _⦋n + 4⦌, ∀ (j) (h : j ≠ i),
      (twoCocycles : SSet.{0}).δ j σ = σ₀.app _ (horn.face i j h) := by
  refine exists_filler_hornVal σ₀ fun ρ hinj hmem => ?_
  obtain rfl := eq_zero_of_notMem_horn ρ hinj hmem
  obtain rfl := eq_succAbove_of_notMem_horn ρ hinj hmem
  have hF := TwoCochain.coboundary_coboundary
    ⟨hornVal σ₀, hornVal_eq_false_of_not_injective σ₀⟩
  have hj : ∀ j : Fin 5, j ≠ i → TwoCochain.coboundary (n := 4)
      ⟨hornVal σ₀, hornVal_eq_false_of_not_injective σ₀⟩
        (Fin.succAboveOrderEmb j).toOrderHom = false := fun j hj =>
    coboundary_hornVal σ₀ _ ((objEquiv_symm_δ_mem_horn_iff j i).2 hj)
  obtain rfl | rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
    fin_cases i <;> simp
  · rw [hj 1 (by decide), hj 2 (by decide), hj 3 (by decide), hj 4 (by decide)] at hF
    simpa using hF
  · rw [hj 0 (by decide), hj 2 (by decide), hj 3 (by decide), hj 4 (by decide)] at hF
    simpa using hF
  · rw [hj 0 (by decide), hj 1 (by decide), hj 3 (by decide), hj 4 (by decide)] at hF
    simpa using hF
  · rw [hj 0 (by decide), hj 1 (by decide), hj 2 (by decide), hj 4 (by decide)] at hF
    simpa using hF
  · rw [hj 0 (by decide), hj 1 (by decide), hj 2 (by decide), hj 3 (by decide)] at hF
    simpa using hF

/-- The simplicial set of normalised `2`-cocycles with values in `Bool` is a quasi-category:
every inner horn has a filler. -/
theorem quasicategory_twoCocycles : (twoCocycles : SSet.{0}).Quasicategory :=
  quasicategory_of_filler _ fun n i σ₀ _ _ =>
    match n, i, σ₀ with
    | 0, _, σ₀ => exists_filler_hornVal σ₀ fun _ hinj _ =>
        absurd (Fintype.card_le_of_injective _ hinj) (by simp)
    | 1, _, σ₀ => exists_filler_three σ₀
    | _ + 2, _, σ₀ => exists_filler_ge_four σ₀

end HigherCat
