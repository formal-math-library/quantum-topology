import Canon.Lemmas.FurtherTheory.OblomkovRozansky.BorelExactness
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.StrictRetract
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.TorusInvariantClasses
import Canon.MatrixFactorization.Equivariant.Sections

/-!
# The strict form of a factorization without corrections

The strict form of a factorization `P` of zero consists of the torus-invariant forms on the Borel
subgroup `B` with values in `P`.  If `P` commutes with `B` and has no corrections, then the orbit
maps `b ↦ b⁻¹ u` embed `P` in its strict form, and every cycle is one of them up to a boundary.

## Main definitions

* `FurtherTheory.toStrict`: the orbit maps, as elements of the strict form.

## Main results

* `FurtherTheory.diff_strictObj_apply`: the differential of the strict form.
* `FurtherTheory.exists_sub_diff_eq_toStrict`: the cycles of the strict form.
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky

namespace FurtherTheory

/-! ### The operators at a point -/

section Forms

variable {I J : Type*} [LinearOrder I] [LinearOrder J] {ι : I ↪ J} {Z Z' V V' : Type*}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] (E : V →ₗ[ℂ] V')
  {M : Finset J → Z → V} {m : Finset I → Z' → V'} {z : Z} {z' : Z'}

theorem ext_map_apply (hι : StrictMono ι) (h : ∀ T : Finset I, E (M (T.map ι) z) = m T z') (a : I)
    (T : Finset I) : E (Forms.ext (ι a) M (T.map ι) z) = Forms.ext a m T z' := by
  rw [Forms.ext_apply, Forms.ext_apply]
  by_cases ha : a ∈ T
  · rw [if_pos (Finset.mem_map_of_mem ι ha), if_pos ha, map_smul, ← Finset.map_erase, h,
      ← Finset.map_singleton, Forms.shuffle_map hι]
  · rw [if_neg (by simpa using ha), if_neg ha, map_zero]

theorem int_map_apply (hι : StrictMono ι) (h : ∀ T : Finset I, E (M (T.map ι) z) = m T z') (a : I)
    (T : Finset I) : E (Forms.int (ι a) M (T.map ι) z) = Forms.int a m T z' := by
  rw [Forms.int, Forms.int]
  by_cases ha : a ∈ T
  · rw [if_pos (Finset.mem_map_of_mem ι ha), if_pos ha, map_zero]
  · rw [if_neg (by simpa using ha), if_neg ha, map_smul, ← Finset.map_insert, h,
      ← Finset.map_singleton, Forms.shuffle_map hι]

end Forms

section Operators

variable {n ℓ : ℕ} {G G' : Type} [Group G] [Group G'] {R₀ : Subalgebra ℂ (G → ℂ)}
  {R₀' : Subalgebra ℂ (G' → ℂ)} {S' : BorelSpace G R₀ n (ℓ + 1)} {S : BorelSpace G' R₀' n 1}
  {W V : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup V] [Module ℂ V] (E : W →ₗ[ℂ] V)
  {ρ : Representation ℂ (EquivGroup G n (ℓ + 1)) W} {ρ' : Representation ℂ (EquivGroup G' n 1) V}
  {M : Finset (Root n (ℓ + 1)) → S'.Point → W} {m : Finset (Root n 1) → S.Point → V}
  {z : S'.Point} {z' : S.Point} (k : Fin (ℓ + 1))

/-- The differential of one copy, on the generators of that copy and at one point. -/
theorem ceOn_inner_apply (hρ : IsRationalRep R₀ ρ) (hρ' : IsRationalRep R₀' ρ')
    (hM : M ∈ S'.cochains W) (hm : m ∈ S.cochains V)
    (h : ∀ T : Finset (Root n 1), E (M (T.map (Root.inner k)) z) = m T z')
    (hlie : ∀ (T : Finset (Root n 1)) a t,
      E (S'.mapRep ρ (rootSubgroup (Root.inner k a) t) (M (T.map (Root.inner k))) z) =
        S.mapRep ρ' (rootSubgroup a t) (m T) z') (T : Finset (Root n 1)) :
    E (S'.ceOn ρ {k} M (T.map (Root.inner k)) z) = S.ce ρ' m T z' := by
  have hι : StrictMono (Root.inner k : Root n 1 ↪ Root n (ℓ + 1)) := Root.mapCopy_strictMono _
  have hf : (Finset.univ.filter fun a : Root n (ℓ + 1) => a.copy ∈ ({k} : Finset (Fin (ℓ + 1)))) =
      (Finset.univ.filter fun a : Root n 1 => a.copy ∈ (Finset.univ : Finset (Fin 1))).map
        (Root.inner k) := by
    ext c
    rcases Root.exists_outer_or_inner k c with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · have ha : (Root.outer k a).copy ≠ k := Fin.succAbove_ne k a.copy
      simp [ha, fun b : Root n 1 => (Root.outer_ne_inner k a b).symm]
    · have hb : (Root.inner k b).copy = k := rfl
      simp [hb, Subsingleton.elim b.copy 0]
  have hl : ∀ (a : Root n 1) (T : Finset (Root n 1)),
      E (S'.lieForm ρ (Root.inner k a) M (T.map (Root.inner k)) z) = S.lieForm ρ' a m T z' :=
    fun a T => by
      have h₁ := curveDeriv_linearMap (E.comp (LinearMap.proj z))
        (curve_mem hρ (Root.inner k a) (hM (T.map (Root.inner k))))
      have h₂ := curveDeriv_linearMap (LinearMap.proj z' : (S.Point → V) →ₗ[ℂ] V)
        (curve_mem hρ' a (hm T))
      exact h₁.symm.trans ((congrArg curveDeriv (funext fun t => hlie T a t)).trans h₂)
  have hb : ∀ (a : Root n 1) (T : Finset (Root n 1)),
      E (S'.bracketForm (Root.inner k a) M (T.map (Root.inner k)) z) = S.bracketForm a m T z' :=
    fun a T => by
      rw [bracketForm, bracketForm, Finset.sum_apply, Finset.sum_apply, Finset.sum_apply,
        Finset.sum_apply, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact ext_map_apply E hι (ext_map_apply E hι (int_map_apply E hι h a)
        (Root.mk a.copy j a.col j.2.2)) (Root.mk a.copy a.row j j.2.1) T
  rw [ce, ceOn, ceOn, hf, Finset.sum_map, Finset.sum_apply, Finset.sum_apply, Finset.sum_apply,
    Finset.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact (map_sub E _ _).trans (congrArg₂ (· - ·) (ext_map_apply E hι (hl a) a T) (hb a T))

/-- The action of a field, on the generators of one copy and at one point. -/
theorem act_inner_apply {W' V' : Type*} [AddCommGroup W'] [Module ℂ W'] [AddCommGroup V']
    [Module ℂ V'] (E' : W' →ₗ[ℂ] V') {σ : W →ₗ[ℂ] W} {σ' : W' →ₗ[ℂ] W'} {τ : V →ₗ[ℂ] V}
    {τ' : V' →ₗ[ℂ] V'} (hσ : ∀ w, E (σ w) = τ (E w)) (hσ' : ∀ w, E' (σ' w) = τ' (E' w))
    {f : S'.Field W W'} {g : S.Field V V'}
    (hf : ∀ (T : Finset (Root n 1)) w, E' (f (T.map (Root.inner k)) z w) = g T z' (E w))
    (h : ∀ T : Finset (Root n 1), E (M (T.map (Root.inner k)) z) = m T z')
    (T : Finset (Root n 1)) :
    E' (S'.act σ σ' f M (T.map (Root.inner k)) z) = S.act τ τ' g m T z' := by
  have hι : StrictMono (Root.inner k : Root n 1 ↪ Root n (ℓ + 1)) := Root.mapCopy_strictMono _
  have hpow : ∀ (j : ℕ) (U : Finset (Root n 1)) w,
      E' ((conjParity σ σ' ^ j) (f (U.map (Root.inner k)) z) w) =
        (conjParity τ τ' ^ j) (g U z') (E w) := fun j U => by
    induction j with
    | zero => exact hf U
    | succ j ih =>
      intro w
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, conjParity_apply,
        conjParity_apply, hσ', ih, hσ]
  have hpow' : (T.map (Root.inner k)).powerset =
      T.powerset.map ⟨Finset.map (Root.inner k), Finset.map_injective _⟩ := by
    ext A
    simp only [Finset.mem_powerset, Finset.mem_map, Function.Embedding.coeFn_mk,
      Finset.subset_map_iff]
    exact ⟨fun ⟨B, hB, e⟩ => ⟨B, hB, e.symm⟩, fun ⟨B, hB, e⟩ => ⟨B, hB, e.symm⟩⟩
  rw [act, act, Forms.mul, Forms.mul, hpow', Finset.sum_map, map_sum]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [Function.Embedding.coeFn_mk, ← Finset.map_sdiff, map_smul, Forms.shuffle_map hι,
    Finset.card_map, LinearMap.id_apply, LinearMap.id_apply, hpow, h]

end Operators

section Strict

variable {n : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n 1}
  {P : MixedFactorization S fun _ => 0}

theorem fibreConst_inner (w : (actionProjection S).fibreModule ((forgetBorel S).pullRep P.rep))
    (z : S.Point) (V : Finset (Root n 1)) (b : (actionProjection S).fibre.Point) :
    (actionProjection S).fibreConst ((forgetBorel S).pullRep P.rep) w (V.map (Root.inner 1))
      ((actionProjection S).equiv.symm (z, b)) = w.1 V b := by
  have h := (actionProjection S).fibreConst_join (ρ := (forgetBorel S).pullRep P.rep) w ∅ V z b
  rw [if_pos rfl, Root.join, Finset.map_empty, Finset.empty_union] at h
  exact h

theorem mapRep_fibreConst_inner
    (w : (actionProjection S).fibreModule ((forgetBorel S).pullRep P.rep)) (z : S.Point)
    (V : Finset (Root n 1)) (b : (actionProjection S).fibre.Point) (h : EquivGroup G n 2) :
    (borelProduct S).mapRep ((forgetBorel S).pullRep P.rep) h
        ((actionProjection S).fibreConst ((forgetBorel S).pullRep P.rep) w (V.map (Root.inner 1)))
        ((actionProjection S).equiv.symm (z, b)) =
      P.rep (restrictHom G n (innerCopy 1) h) (w.1 V (translate h⁻¹ b)) := by
  rw [mapRep_apply, Projection.equiv_symm_smul, fibreConst_inner]
  rfl

/-- The differential of the strict form on a form on the Borel subgroup. -/
theorem diff_strictObj_apply
    (w : (actionProjection S).fibreModule ((forgetBorel S).pullRep P.rep)) (z : S.Point)
    (V : Finset (Root n 1)) (b : (actionProjection S).fibre.Point) :
    ((strictObj P).diff ∅ z w).1 V b =
      (borelProduct S).ceOn ((forgetBorel S).pullRep P.rep) {1}
          ((actionProjection S).fibreConst ((forgetBorel S).pullRep P.rep) w)
          (V.map (Root.inner 1)) ((actionProjection S).equiv.symm (z, b)) +
        (borelProduct S).act P.sign P.sign ((forgetBorel S).comap P.diff)
          ((actionProjection S).fibreConst ((forgetBorel S).pullRep P.rep) w)
          (V.map (Root.inner 1)) ((actionProjection S).equiv.symm (z, b)) := by
  show Root.joinSign (actionProjection S).copy ∅ V •
    (_ + _ : Finset (Root n 2) → (borelProduct S).Point → P.carrier) (Root.join (1 : Fin 2) ∅ V)
      ((actionProjection S).equiv.symm (z, b)) = _
  rw [Root.joinSign_empty, one_smul, Root.join, Finset.map_empty, Finset.empty_union]
  rfl

end Strict

variable {n : ℕ}

/-! ### The torus -/

/-- An element of the torus of `B`. -/
abbrev torusPart (n : ℕ) (c : Fin n → ℂˣ) : StrongGroup Unit n 1 :=
  ((), fun _ => c, 1)

theorem restrictHom_copyTorus_inner (c : Fin n → ℂˣ) :
    restrictHom Unit n (innerCopy (1 : Fin 2)) (strongIncl Unit n 2 (copyTorus Unit 1 c)) =
      strongIncl Unit n 1 (torusPart n c) :=
  Prod.ext rfl (Prod.ext (funext fun _ => by simp [copyTorus, innerCopy, strongIncl]) rfl)

theorem monomialWeight_copyTorus_inner (V : Finset (Root n 1)) (c : Fin n → ℂˣ) :
    monomialWeight Unit (V.map (Root.inner (1 : Fin 2))) (copyTorus Unit 1 c) =
      monomialWeight Unit V (torusPart n c) := by
  rw [monomialWeight_map]
  exact congrArg (monomialWeight Unit V)
    (Prod.ext rfl (Prod.ext (funext fun _ => by simp [restrictStrong, copyTorus, innerCopy]) rfl))

/-! ### The forms on the Borel subgroup -/

variable {S : BorelSpace Unit unitFunctions n 1} {P : MixedFactorization S fun _ => 0}

/-- The second copy acts on the Borel subgroup by right translations. -/
theorem translate_eq_rightTranslate {h : EquivGroup Unit n 2} (h₀ : h.2.1 0 = 1)
    (b : borelSubgroup n) :
    translate h b = rightTranslate (restrictHom Unit n (innerCopy (1 : Fin 2)) h) b := by
  show h.2.1 0 * b * (h.2.1 1)⁻¹ = b * (h.2.1 1)⁻¹
  rw [h₀, one_mul]

/-- The differential of the second copy on the forms on the Borel subgroup. -/
theorem ceOn_fibreConst_apply
    (w : (actionProjection S).fibreModule ((forgetBorel S).pullRep P.rep)) (z : S.Point)
    (V : Finset (Root n 1)) (b : (actionProjection S).fibre.Point) :
    (borelProduct S).ceOn ((forgetBorel S).pullRep P.rep) {1}
        ((actionProjection S).fibreConst ((forgetBorel S).pullRep P.rep) w)
        (V.map (Root.inner 1)) ((actionProjection S).equiv.symm (z, b)) =
      (rightTranslations n).ce P.rep w.1 V b := by
  refine ceOn_inner_apply (S := rightTranslations n) (ρ' := P.rep) LinearMap.id 1
    ((forgetBorel S).isRationalRep_pullRep P.rational) P.rational (Projection.fibreConst_mem _)
    w.2.1 (fun T => fibreConst_inner w z T b) (fun T a t => ?_) V
  refine (mapRep_fibreConst_inner w z T b _).trans ?_
  have hc : (Root.inner (1 : Fin 2) a).copy = 1 := rfl
  have h : restrictHom Unit n (innerCopy (1 : Fin 2)) (rootSubgroup (Root.inner 1 a) t) =
    rootSubgroup a t := restrictHom_rootSubgroup_map (innerCopy 1) a t
  refine congrArg₂ (fun g c => P.rep g (w.1 T c)) h ((translate_eq_rightTranslate
    (by simp [rootSubgroup, hc]) b).trans (congrArg (rightTranslate · b) ?_))
  rw [map_inv, h]

/-- The differential of a factorization without corrections on the forms on the Borel subgroup. -/
theorem act_fibreConst_apply (hP : ∀ T, T ≠ ∅ → P.diff T = 0)
    (w : (actionProjection S).fibreModule ((forgetBorel S).pullRep P.rep)) (z : S.Point)
    (V : Finset (Root n 1)) (b : (actionProjection S).fibre.Point) :
    (borelProduct S).act P.sign P.sign ((forgetBorel S).comap P.diff)
        ((actionProjection S).fibreConst ((forgetBorel S).pullRep P.rep) w)
        (V.map (Root.inner 1)) ((actionProjection S).equiv.symm (z, b)) =
      (-1 : ℂ) ^ V.card • P.diff ∅ (borelIncl Unit n b⁻¹ • z) (w.1 V b) := by
  have e : (forgetBorel S).comap P.diff =
      Forms.single ∅ fun p => P.diff ∅ ((forgetBorel S).toFun p) := by
    have h : P.diff = Forms.single ∅ (P.diff ∅) := funext fun T => by
      by_cases hT : T = ∅
      · rw [hT, Forms.single_apply_self]
      · rw [hP T hT, Forms.single_apply_ne hT]
    conv_lhs => rw [h]
    exact Forms.comap_single _ _ _
  rw [e, act_single_empty P.sign_sign fun z w => by simpa using P.homogeneous.parity ∅ _ w,
    Forms.signedMap, Finset.card_map, fibreConst_inner]
  rfl

/-- The differential of the strict form of a factorization without corrections. -/
theorem diff_strictObj_of_strict (hP : ∀ T, T ≠ ∅ → P.diff T = 0)
    (w : (actionProjection S).fibreModule ((forgetBorel S).pullRep P.rep)) (z : S.Point)
    (V : Finset (Root n 1)) (b : (actionProjection S).fibre.Point) :
    ((strictObj P).diff ∅ z w).1 V b = (rightTranslations n).ce P.rep w.1 V b +
      (-1 : ℂ) ^ V.card • P.diff ∅ (borelIncl Unit n b⁻¹ • z) (w.1 V b) :=
  (diff_strictObj_apply w z V b).trans (congrArg₂ (· + ·) (ceOn_fibreConst_apply w z V b)
    (act_fibreConst_apply hP w z V b))

/-- The forms of the fibre are the cochains on the Borel subgroup that the torus fixes. -/
theorem mem_fibreModule_iff {w : Finset (Root n 1) → borelSubgroup n → P.carrier} :
    w ∈ (actionProjection S).fibreModule ((forgetBorel S).pullRep P.rep) ↔
      w ∈ (rightTranslations n).cochains P.carrier ∧
        ∀ t, (rightTranslations n).formRep P.rep ((), t, 1) w = w := by
  have h (c : Fin n → ℂˣ) : (actionProjection S).torusAction ((forgetBorel S).pullRep P.rep) c w =
      (rightTranslations n).formRep P.rep (torusPart n c) w := by
    funext V b
    refine congrArg₂ (· • ·) (congrArg Units.val (monomialWeight_copyTorus_inner V c)) ?_
    refine congrArg₂ (fun g d => P.rep g (w V d)) (restrictHom_copyTorus_inner c) ?_
    have h₀ : (strongIncl Unit n 2 (copyTorus Unit (1 : Fin 2) c))⁻¹.2.1 0 = 1 := by
      simp [copyTorus, strongIncl]
    exact (translate_eq_rightTranslate h₀ b).trans (congrArg (rightTranslate · b)
      ((map_inv _ _).trans (congrArg _ (restrictHom_copyTorus_inner c))))
  refine and_congr_right fun _ => ⟨fun hw t => ?_, fun hw c => (h c).trans (hw fun _ => c)⟩
  have ht : t = fun _ => t 0 := funext fun k => congrArg t (Subsingleton.elim k 0)
  rw [ht]
  exact (h (t 0)).symm.trans (hw (t 0))

/-! ### Exactness -/

/-- The forms on the Borel subgroup with values in a factorization, whose differential is
forgotten. -/
def plainForms (P : MixedFactorization S fun _ => 0) :
    MixedFactorization (rightTranslations n) fun _ => 0 :=
  EquivariantFactorization.ofStrict _ _ P.rep P.rational P.sign P.sign_sign P.sign_rep (fun _ => 0)
    (fun _ => Submodule.zero_mem _) (fun _ _ => by simp) (fun _ _ _ => by simp)
    (fun _ _ _ _ => by simp) fun _ _ => by simp

theorem total_plainForms (m : Finset (Root n 1) → borelSubgroup n → P.carrier) :
    (plainForms P).total m = (rightTranslations n).ce P.rep m := by
  have h := act_single_empty (S := rightTranslations n) (σ' := P.sign) P.sign_sign
    (L := fun _ => (0 : P.carrier →ₗ[ℂ] P.carrier)) (fun _ _ => by simp) m
  refine (congrArg ((rightTranslations n).ce P.rep m + ·) h).trans ?_
  funext T b
  simp [Forms.signedMap]

/-- A closed form of positive degree on the fibre is exact. -/
theorem exists_fibre_ce_eq {w : Finset (Root n 1) → borelSubgroup n → P.carrier}
    (hw : w ∈ (actionProjection S).fibreModule ((forgetBorel S).pullRep P.rep)) (hw₀ : w ∅ = 0)
    (hce : (rightTranslations n).ce P.rep w = 0) :
    ∃ y ∈ (actionProjection S).fibreModule ((forgetBorel S).pullRep P.rep),
      (rightTranslations n).ce P.rep y = w := by
  obtain ⟨hc, ht⟩ := mem_fibreModule_iff.1 hw
  obtain ⟨y, hy, e⟩ := exists_ce_eq P.rational hc hw₀ hce
  obtain ⟨y', hy', ht', e'⟩ := exists_invariant_primitive (plainForms P) hy
    (e.symm.trans (total_plainForms y).symm) ht
  exact ⟨y', mem_fibreModule_iff.2 ⟨hy', ht'⟩, (total_plainForms y').symm.trans e'⟩

theorem degreePart_mem (k : ℕ) {w : Finset (Root n 1) → borelSubgroup n → P.carrier}
    (hw : w ∈ (actionProjection S).fibreModule ((forgetBorel S).pullRep P.rep)) :
    degreePart _ _ k w ∈ (actionProjection S).fibreModule ((forgetBorel S).pullRep P.rep) := by
  obtain ⟨hc, ht⟩ := mem_fibreModule_iff.1 hw
  refine mem_fibreModule_iff.2 ⟨fun V => ?_, fun t => funext fun V => ?_⟩
  · rw [degreePart_apply]
    split_ifs
    exacts [hc V, Submodule.zero_mem _]
  · have h := congrFun (ht t) V
    refine (congrArg (fun x => (monomialWeight Unit V ((), t, 1) : ℂ) •
      (rightTranslations n).mapRep P.rep (strongIncl Unit n 1 ((), t, 1)) x)
        (degreePart_apply k w V)).trans (Eq.trans ?_ (degreePart_apply k w V).symm)
    split_ifs
    exacts [h, (congrArg (_ • ·) (map_zero _)).trans (smul_zero _)]

/-- The Chevalley–Eilenberg differential of the forms on the fibre. -/
def fibreCe (P : MixedFactorization S fun _ => 0) :
    (strictObj P).carrier →ₗ[ℂ] (Finset (Root n 1) → borelSubgroup n → P.carrier) where
  toFun w := (rightTranslations n).ce P.rep w.1
  map_add' v w := ceOn_add (S := rightTranslations n) P.rational v.2.1 w.2.1
  map_smul' c w := ceOn_smul (S := rightTranslations n) P.rational c w.2.1

/-- A closed form of degree `k + 1` on the fibre is exact. -/
theorem exists_degreePart_ce_eq {k : ℕ} {w : (strictObj P).carrier}
    (hw : degreePart _ _ (k + 1) w.1 = w.1) (hce : fibreCe P w = 0) :
    ∃ y : (strictObj P).carrier, degreePart _ _ k y.1 = y.1 ∧ fibreCe P y = w.1 := by
  have hw₀ : w.1 ∅ = 0 := (congrFun hw ∅).symm.trans ((degreePart_apply _ _ _).trans
    (if_neg (Nat.succ_ne_zero k).symm))
  obtain ⟨y, hy, e⟩ := exists_fibre_ce_eq w.2 hw₀ hce
  refine ⟨⟨degreePart _ _ k y, degreePart_mem k hy⟩, degreePart_degreePart k y,
    (ce_degreePart P.rational (mem_fibreModule_iff.1 hy).1 k).trans ((congrArg _ e).trans hw)⟩

/-! ### Sections -/

/-- A regular map to the range of a linear map lifts. -/
theorem exists_regular_lift {Z : Type*} {A : Subalgebra ℂ (Z → ℂ)} {M N : Type*} [AddCommGroup M]
    [Module ℂ M] [AddCommGroup N] [Module ℂ N] (f : M →ₗ[ℂ] N) {g : Z → N}
    (hg : g ∈ regularMaps A N) (h : ∀ z, g z ∈ LinearMap.range f) :
    ∃ g' ∈ regularMaps A M, ∀ z, f (g' z) = g z := by
  obtain ⟨s, hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  exact ⟨fun z => s ⟨g z, h z⟩, linearMap_comp_mem_regularMaps s (codRestrict_mem_regularMaps hg h),
    fun z => congrArg Subtype.val (LinearMap.congr_fun hs ⟨g z, h z⟩)⟩

/-- A family of closed forms of degree `k + 1` is the boundary of a family. -/
theorem exists_section_ce_eq {k : ℕ} {m : S.Point → (strictObj P).carrier}
    (hm : m ∈ regularMaps S.ring (strictObj P).carrier)
    (hdeg : ∀ z, degreePart _ _ (k + 1) (m z).1 = (m z).1) (hce : ∀ z, fibreCe P (m z) = 0) :
    ∃ y ∈ regularMaps S.ring (strictObj P).carrier,
      ∀ z, degreePart _ _ k (y z).1 = (y z).1 ∧ fibreCe P (y z) = (m z).1 := by
  let M : Submodule ℂ (strictObj P).carrier :=
    { carrier := {y | degreePart _ _ k y.1 = y.1}
      add_mem' := fun {x y} hx hy => (map_add _ _ _).trans (congrArg₂ (· + ·) hx hy)
      zero_mem' := map_zero _
      smul_mem' := fun c x hx => (map_smul _ c _).trans (congrArg (c • ·) hx) }
  obtain ⟨y, hy, e⟩ := exists_regular_lift ((fibreCe P).comp M.subtype)
    (linearMap_comp_mem_regularMaps
      ((actionProjection S).fibreModule ((forgetBorel S).pullRep P.rep)).subtype hm) fun z => by
      obtain ⟨y, hy, e⟩ := exists_degreePart_ce_eq (hdeg z) (hce z)
      exact ⟨⟨y, hy⟩, e⟩
  exact ⟨fun z => (y z).1, linearMap_comp_mem_regularMaps M.subtype hy, fun z => ⟨(y z).2, e z⟩⟩

theorem diff_strictObj_of_apply_eq_zero (hP : ∀ T, T ≠ ∅ → P.diff T = 0) {w : (strictObj P).carrier}
    {V : Finset (Root n 1)} (hw : w.1 V = 0) (z : S.Point) :
    ((strictObj P).diff ∅ z w).1 V = fibreCe P w V := by
  funext b
  refine (diff_strictObj_of_strict hP w z V b).trans ((congrArg (_ + ·) ?_).trans (add_zero _))
  exact (congrArg (fun u : P.carrier => (-1 : ℂ) ^ V.card • P.diff ∅ (borelIncl Unit n b⁻¹ • z) u)
    (congrFun hw b)).trans ((congrArg _ (map_zero _)).trans (smul_zero _))

/-- Modulo boundaries, a cycle of the strict form of a factorization without corrections has only a
part of degree zero. -/
theorem exists_sub_diff (hP : ∀ T, T ≠ ∅ → P.diff T = 0) (k : ℕ)
    {m : S.Point → (strictObj P).carrier} (hm : m ∈ regularMaps S.ring (strictObj P).carrier)
    (hdeg : ∀ z V, k < V.card → (m z).1 V = 0) (hD : ∀ z, (strictObj P).diff ∅ z (m z) = 0) :
    ∃ y ∈ regularMaps S.ring (strictObj P).carrier,
      ∀ z V, V ≠ ∅ → (m z - (strictObj P).diff ∅ z (y z)).1 V = 0 := by
  induction k generalizing m with
  | zero =>
    refine ⟨0, Submodule.zero_mem _, fun z V hV => ?_⟩
    rw [Pi.zero_apply, map_zero, sub_zero]
    exact hdeg z V (Finset.card_pos.2 (Finset.nonempty_of_ne_empty hV))
  | succ k ih =>
    let top : (strictObj P).carrier →ₗ[ℂ] (strictObj P).carrier :=
      (degreePart _ _ (k + 1)).restrict fun _ => degreePart_mem (k + 1)
    have hce : ∀ z, fibreCe P (top (m z)) = 0 := fun z => by
      refine (ce_degreePart (S := rightTranslations n) P.rational (m z).2.1 (k + 1)).trans
        (funext fun V => (degreePart_apply _ _ _).trans ?_)
      split_ifs with hV
      · exact (diff_strictObj_of_apply_eq_zero hP (hdeg z V (by omega)) z).symm.trans
          (congrArg (fun w : (strictObj P).carrier => w.1 V) (hD z))
      · rfl
    obtain ⟨y₁, hy₁, e₁⟩ := exists_section_ce_eq (linearMap_comp_mem_regularMaps top hm)
      (fun z => degreePart_degreePart (k + 1) (m z).1) hce
    have hDy := apply_mem_regularMaps ((strictObj P).homogeneous.regular ∅) hy₁
    have hdeg' : ∀ z V, k < V.card → (m z - (strictObj P).diff ∅ z (y₁ z)).1 V = 0 := by
      intro z V hV
      have h₀ : (y₁ z).1 V = 0 := (congrFun (e₁ z).1 V).symm.trans ((degreePart_apply _ _ _).trans
        (if_neg (by omega)))
      have h₁ : ((strictObj P).diff ∅ z (y₁ z)).1 V = (m z).1 V := by
        refine ((diff_strictObj_of_apply_eq_zero hP h₀ z).trans (congrFun (e₁ z).2 V)).trans
          ((degreePart_apply _ _ _).trans ?_)
        split_ifs with h
        exacts [rfl, (hdeg z V (by omega)).symm]
      exact sub_eq_zero.2 h₁.symm
    obtain ⟨y₂, hy₂, e₂⟩ := ih (sub_mem hm hDy) hdeg' fun z => by
      rw [Pi.sub_apply, map_sub, hD, diff_diff_empty _ hy₁, zero_smul, sub_zero]
    refine ⟨y₁ + y₂, add_mem hy₁ hy₂, fun z V hV => ?_⟩
    rw [Pi.add_apply, map_add, ← sub_sub]
    exact e₂ z V hV

/-! ### The orbit maps -/

theorem single_orbitMap_mem (u : P.carrier) : Forms.single ∅ (orbitMap P.rep u) ∈
    (actionProjection S).fibreModule ((forgetBorel S).pullRep P.rep) := by
  refine mem_fibreModule_iff.2 ⟨single_mem_cochains (S := rightTranslations n) ∅
    (orbitMap_mem_regularMaps P.rational u), fun t => funext fun V => ?_⟩
  have ht : strongIncl Unit n 1 ((), t, 1) = borelIncl Unit n (borelDiag (t 0)) :=
    Prod.ext rfl (Prod.ext (funext fun k => congrArg (fun k => borelDiag (t k))
      (Subsingleton.elim k 0)) rfl)
  show (monomialWeight Unit V ((), t, 1) : ℂ) • (rightTranslations n).mapRep P.rep
    (strongIncl Unit n 1 ((), t, 1)) (Forms.single ∅ (orbitMap P.rep u) V) =
      Forms.single ∅ (orbitMap P.rep u) V
  by_cases hV : V = ∅
  · rw [hV, Forms.single_apply_self, ht]
    exact (congrArg ((monomialWeight Unit (∅ : Finset (Root n 1)) ((), t, 1) : ℂ) • ·)
      (mapRep_orbitMap u (borelDiag (t 0)))).trans (one_smul ℂ _)
  · have e : Forms.single ∅ (orbitMap P.rep u) V = 0 := Forms.single_apply_ne hV _
    refine (congrArg (fun x => (monomialWeight Unit V ((), t, 1) : ℂ) •
      (rightTranslations n).mapRep P.rep (strongIncl Unit n 1 ((), t, 1)) x) e).trans
        (Eq.trans ?_ e.symm)
    exact (congrArg ((monomialWeight Unit V ((), t, 1) : ℂ) • ·)
      (map_zero ((rightTranslations n).mapRep P.rep _))).trans (smul_zero _)

/-- The orbit map of a vector of a factorization, as an element of its strict form. -/
def toStrict (P : MixedFactorization S fun _ => 0) :
    P.carrier →ₗ[ℂ] (strictObj P).carrier :=
  (orbitForm P.rep).codRestrict
    ((actionProjection S).fibreModule ((forgetBorel S).pullRep P.rep)) single_orbitMap_mem

/-- The value at the identity of a form of degree zero. -/
def valueAtOne (P : MixedFactorization S fun _ => 0) :
    (strictObj P).carrier →ₗ[ℂ] P.carrier where
  toFun w := w.1 ∅ (1 : borelSubgroup n)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem valueAtOne_toStrict (u : P.carrier) : valueAtOne P (toStrict P u) = u := by
  show P.rep (borelIncl Unit n 1⁻¹) u = u
  rw [inv_one, map_one, map_one, Module.End.one_apply]

theorem ce_apply_empty {x : Finset (Root n 1) → borelSubgroup n → P.carrier}
    (hx : x ∈ (rightTranslations n).cochains P.carrier) :
    (rightTranslations n).ce P.rep x ∅ = 0 :=
  ce_eq_zero_of_card P.rational hx fun U hU => absurd hU (by simp)

/-- The value at the identity commutes with the differentials. -/
theorem valueAtOne_diff (hP : ∀ T, T ≠ ∅ → P.diff T = 0) (z : S.Point) (w : (strictObj P).carrier) :
    valueAtOne P ((strictObj P).diff ∅ z w) = P.diff ∅ z (valueAtOne P w) := by
  refine (diff_strictObj_of_strict hP w z ∅ (1 : borelSubgroup n)).trans ?_
  refine (congrArg₂ (· + ·) (congrFun (ce_apply_empty w.2.1) (1 : borelSubgroup n)) ?_).trans
    (zero_add _)
  refine (one_smul ℂ _).trans (congrArg (fun p => P.diff ∅ p (w.1 ∅ (1 : borelSubgroup n))) ?_)
  rw [inv_one, map_one, one_smul]

/-- The orbit maps commute with the differentials. -/
theorem diff_toStrict (hP : ∀ T, T ≠ ∅ → P.diff T = 0) (hs : IsStrict P.rep P.rep 1 P.diff)
    (z : S.Point) (u : P.carrier) :
    (strictObj P).diff ∅ z (toStrict P u) = toStrict P (P.diff ∅ z u) := by
  refine Subtype.ext (funext fun V => funext fun b : borelSubgroup n => ?_)
  refine (diff_strictObj_of_strict hP (toStrict P u) z V b).trans ?_
  refine (congrArg₂ (· + ·) (congrFun (congrFun (ce_single_orbitMap u) V) b) ?_).trans (zero_add _)
  by_cases hV : V = ∅
  · subst hV
    refine (one_smul ℂ _).trans ((hs (borelIncl Unit n b⁻¹) z u).trans ?_)
    exact (congrArg (· • _) (one_zpow _)).trans (one_smul ℂ _)
  · show (-1 : ℂ) ^ V.card • P.diff ∅ (borelIncl Unit n b⁻¹ • z) (orbitForm P.rep u V b) =
      orbitForm P.rep (P.diff ∅ z u) V b
    rw [orbitForm_apply_of_ne hV, orbitForm_apply_of_ne hV, Pi.zero_apply, map_zero, smul_zero]

theorem translate_extendHom (h : EquivGroup Unit n 1) (b : borelSubgroup n) :
    translate (extendHom Unit n 1 h)⁻¹ b = (h.2.1 0)⁻¹ * b := by
  have h₀ : (extendHom Unit n 1 h).2.1 0 = h.2.1 0 :=
    Fin.insertNth_apply_succAbove (1 : Fin 2) (α := fun _ => borelSubgroup n) 1 h.2.1 0
  have h₁ : (extendHom Unit n 1 h).2.1 1 = 1 :=
    Fin.insertNth_apply_same (1 : Fin 2) (α := fun _ => borelSubgroup n) 1 h.2.1
  show ((extendHom Unit n 1 h).2.1 0)⁻¹ * b * ((extendHom Unit n 1 h).2.1 1)⁻¹⁻¹ = _
  rw [h₀, h₁, inv_one, inv_one, mul_one]

theorem toStrict_rep (h : EquivGroup Unit n 1) (u : P.carrier) :
    (strictObj P).rep h (toStrict P u) = toStrict P (P.rep h u) := by
  refine Subtype.ext (funext fun V => funext fun b : borelSubgroup n => ?_)
  have hg : restrictHom Unit n (innerCopy (1 : Fin 2)) (extendHom Unit n 1 h) *
      borelIncl Unit n ((h.2.1 0)⁻¹ * b)⁻¹ = borelIncl Unit n b⁻¹ * h := by
    refine Prod.ext rfl (Prod.ext (funext fun k => ?_) ?_)
    · have h₁ : (extendHom Unit n 1 h).2.1 1 = 1 :=
        Fin.insertNth_apply_same (1 : Fin 2) (α := fun _ => borelSubgroup n) 1 h.2.1
      show (extendHom Unit n 1 h).2.1 1 * ((h.2.1 0)⁻¹ * b)⁻¹ = b⁻¹ * h.2.1 k
      rw [h₁, Subsingleton.elim k 0, one_mul, mul_inv_rev, inv_inv]
    · exact mul_comm h.2.2 1
  show ((h.2.2.2 : ℂ)⁻¹ ^ V.card) • P.rep (restrictHom Unit n (innerCopy (1 : Fin 2))
    (extendHom Unit n 1 h)) (orbitForm P.rep u V (translate (extendHom Unit n 1 h)⁻¹ b)) =
      orbitForm P.rep (P.rep h u) V b
  rw [translate_extendHom]
  by_cases hV : V = ∅
  · subst hV
    refine (one_smul ℂ _).trans ?_
    show P.rep _ (P.rep _ u) = P.rep (borelIncl Unit n b⁻¹) (P.rep h u)
    rw [← Module.End.mul_apply, ← map_mul, hg, map_mul, Module.End.mul_apply]
  · rw [orbitForm_apply_of_ne hV, orbitForm_apply_of_ne hV, Pi.zero_apply, Pi.zero_apply, map_zero,
      smul_zero]

theorem toStrict_sign (u : P.carrier) :
    (strictObj P).sign (toStrict P u) = toStrict P (P.sign u) := by
  refine Subtype.ext (funext fun V => funext fun b : borelSubgroup n => ?_)
  show (-1 : ℂ) ^ V.card • P.sign (orbitForm P.rep u V b) = orbitForm P.rep (P.sign u) V b
  by_cases hV : V = ∅
  · subst hV
    exact (one_smul ℂ _).trans (P.sign_rep _ u)
  · rw [orbitForm_apply_of_ne hV, orbitForm_apply_of_ne hV, Pi.zero_apply, map_zero, smul_zero]

/-- A closed form of degree zero is an orbit map. -/
theorem eq_toStrict {w : (strictObj P).carrier} (hw : ∀ V, V ≠ ∅ → w.1 V = 0)
    (hce : fibreCe P w = 0) : w = toStrict P (valueAtOne P w) := by
  have hsingle : w.1 = Forms.single ∅ (w.1 ∅) := funext fun V => by
    by_cases hV : V = ∅
    · rw [hV, Forms.single_apply_self]
    · rw [hw V hV, Forms.single_apply_ne hV]
  have ht : ∀ c (b : borelSubgroup n),
      P.rep (borelIncl Unit n (borelDiag c)) (w.1 ∅ (b * borelDiag c)) = w.1 ∅ b := fun c b => by
    have h := congrFun (congrFun ((mem_fibreModule_iff.1 w.2).2 fun _ => c) ∅) b
    refine Eq.trans ?_ ((one_smul ℂ _).symm.trans h)
    exact congrArg (fun d : borelSubgroup n => P.rep (borelIncl Unit n (borelDiag c))
      (w.1 ∅ (b * d))) (inv_inv (borelDiag c)).symm
  have h := apply_eq_of_ce_single P.rational (w.2.1 ∅) ((congrArg _ hsingle.symm).trans hce) ht
  exact Subtype.ext (hsingle.trans (congrArg (Forms.single ∅) (funext h)))

/-- **Every cycle of the strict form is an orbit map up to a boundary.** -/
theorem exists_sub_diff_eq_toStrict (hP : ∀ T, T ≠ ∅ → P.diff T = 0)
    {m : S.Point → (strictObj P).carrier} (hm : m ∈ regularMaps S.ring (strictObj P).carrier)
    (hD : ∀ z, (strictObj P).diff ∅ z (m z) = 0) :
    ∃ y ∈ regularMaps S.ring (strictObj P).carrier,
      ∀ z, m z - (strictObj P).diff ∅ z (y z) =
        toStrict P (valueAtOne P (m z - (strictObj P).diff ∅ z (y z))) := by
  obtain ⟨y, hy, e⟩ := exists_sub_diff hP (Finset.univ : Finset (Root n 1)).card hm
    (fun z V hV => absurd (Finset.card_le_univ V) (not_le.2 hV)) hD
  refine ⟨y, hy, fun z => eq_toStrict (e z) (funext fun V => ?_)⟩
  by_cases hV : V = ∅
  · subst hV
    exact ce_apply_empty (m z - (strictObj P).diff ∅ z (y z)).2.1
  · refine (diff_strictObj_of_apply_eq_zero hP (e z V hV) z).symm.trans ?_
    rw [map_sub, hD, diff_diff_empty _ hy, zero_smul, sub_zero]
    rfl

end FurtherTheory
