import Mathlib.Algebra.Lie.Solvable
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.RingTheory.IntegralDomain
import Mathlib.Data.Nat.Prime.Infinite

/-!
# Graded Lie algebras with zero component in degree zero

A Lie algebra graded by `ZMod n` whose component of degree zero vanishes is solvable (Kreknin's
theorem). Consequently, a Lie algebra graded by a finite set of nonzero scalars of a field,
multiplicatively, with no component of degree one is solvable.

The proof of Kreknin's theorem raises the lower bound of the degrees of the generators: if an
iterated derived algebra of every graded subalgebra is generated in degrees `≥ k`, then an iterated
derived algebra is generated in degrees `≥ k + 1`.

## Main results

* `LieAlgebra.isSolvable_of_zmod_graded`: Kreknin's theorem.
* `LieAlgebra.isSolvable_of_scalar_graded`: the version for multiplicative gradings by scalars.
-/

noncomputable section

open Submodule

namespace LieAlgebra.ModGraded

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] {n : ℕ}

/-- A family of submodules indexed by `ZMod n`, without degree zero, closed under the bracket. -/
structure IsClosed (W : ZMod n → Submodule R L) : Prop where
  zero : W 0 = ⊥
  lie_mem : ∀ {a b : ZMod n} {x y : L}, x ∈ W a → y ∈ W b → ⁅x, y⁆ ∈ W (a + b)

variable (R) in
/-- The left-normed brackets of homogeneous elements whose degrees are at least `k`. -/
inductive Word (W : ZMod n → Submodule R L) (k : ℕ) : ZMod n → L → Prop
  | gen {a : ZMod n} {x : L} : k ≤ a.val → x ∈ W a → Word W k a x
  | lie {a b : ZMod n} {u x : L} :
      Word W k a u → k ≤ b.val → x ∈ W b → Word W k (a + b) ⁅u, x⁆

/-- The span of the brackets of degree `a` of homogeneous elements of degree at least `k`. -/
def wordSpan (W : ZMod n → Submodule R L) (k : ℕ) (a : ZMod n) : Submodule R L :=
  span R {x | Word R W k a x}

variable {W : ZMod n → Submodule R L} {k : ℕ}

theorem Word.mem (hW : IsClosed W) {a : ZMod n} {x : L} (h : Word R W k a x) : x ∈ W a := by
  induction h with
  | gen _ h => exact h
  | lie _ _ hx ih => exact hW.lie_mem ih hx

theorem mem_wordSpan_of_le {a : ZMod n} {x : L} (ha : k ≤ a.val) (hx : x ∈ W a) :
    x ∈ wordSpan W k a :=
  subset_span (.gen ha hx)

theorem lie_gen_mem_wordSpan {a b : ZMod n} {u x : L} (hu : u ∈ wordSpan W k a)
    (hb : k ≤ b.val) (hx : x ∈ W b) : ⁅u, x⁆ ∈ wordSpan W k (a + b) := by
  induction hu using span_induction with
  | mem u hu => exact subset_span (.lie hu hb hx)
  | zero => simp
  | add u v _ _ hu hv => rw [add_lie]; exact add_mem hu hv
  | smul c u _ hu => rw [smul_lie]; exact smul_mem _ c hu

theorem lie_mem_wordSpan {a b : ZMod n} {u v : L} (hu : u ∈ wordSpan W k a)
    (hv : v ∈ wordSpan W k b) : ⁅u, v⁆ ∈ wordSpan W k (a + b) := by
  induction hv using span_induction with
  | mem v hv =>
    induction hv generalizing a u with
    | gen hb hx => exact lie_gen_mem_wordSpan hu hb hx
    | @lie b₁ b₂ v x _ hb hx ih =>
      rw [leibniz_lie u v x, ← lie_skew v ⁅u, x⁆]
      refine add_mem ?_ ?_
      · rw [← add_assoc]
        exact lie_gen_mem_wordSpan (ih hu) hb hx
      · refine neg_mem ?_
        rw [add_left_comm, add_comm b₁]
        exact ih (lie_gen_mem_wordSpan hu hb hx)
  | zero => simp
  | add x y _ _ hx hy => rw [lie_add]; exact add_mem hx hy
  | smul c x _ hx => rw [lie_smul]; exact smul_mem _ c hx

/-- The derived family: degree `c` is spanned by the brackets of degrees `a + b = c`. -/
def derived (W : ZMod n → Submodule R L) (c : ZMod n) : Submodule R L :=
  span R {z | ∃ a b, a + b = c ∧ ∃ x ∈ W a, ∃ y ∈ W b, ⁅x, y⁆ = z}

theorem derived_le (hW : IsClosed W) (c : ZMod n) : derived W c ≤ W c :=
  span_le.mpr <| by rintro _ ⟨a, b, rfl, x, hx, y, hy, rfl⟩; exact hW.lie_mem hx hy

theorem lie_mem_derived {a b : ZMod n} {x y : L} (hx : x ∈ W a) (hy : y ∈ W b) :
    ⁅x, y⁆ ∈ derived W (a + b) :=
  subset_span ⟨a, b, rfl, x, hx, y, hy, rfl⟩

theorem isClosed_derived (hW : IsClosed W) : IsClosed (derived W) where
  zero := eq_bot_iff.mpr ((derived_le hW 0).trans hW.zero.le)
  lie_mem hx hy := lie_mem_derived (derived_le hW _ hx) (derived_le hW _ hy)

theorem isClosed_iterate_derived (hW : IsClosed W) : ∀ m, IsClosed (derived^[m] W)
  | 0 => hW
  | m + 1 => by
    rw [Function.iterate_succ_apply']
    exact isClosed_derived (isClosed_iterate_derived hW m)

theorem val_ne_zero_of_mem (hW : IsClosed W) {a : ZMod n} {x : L} (hx : x ∈ W a) (h0 : x ≠ 0) :
    a.val ≠ 0 := fun h ↦ h0 <| by
  rwa [(ZMod.val_eq_zero a).mp h, hW.zero, mem_bot] at hx

variable [NeZero n]

/-- The representative of a sum is the sum of the representatives, or is less by `n`. -/
theorem val_add_cases (a b : ZMod n) :
    (a + b).val = a.val + b.val ∨ (a + b).val + n = a.val + b.val :=
  (lt_or_ge (a.val + b.val) n).imp ZMod.val_add_of_lt
    fun h ↦ (ZMod.val_add_val_of_le h).symm

/-- The key step: a bracket of degree `k` of a word in degrees `≥ k` and a homogeneous element is
a combination of words in degrees `≥ k + 1`. -/
theorem lie_mem_wordSpan_succ (hW : IsClosed W) (hkn : k < n) :
    ∀ (j : ℕ) {a b : ZMod n} {u v : L}, b.val = j → Word R W k a u → v ∈ W b →
      a + b = (k : ZMod n) → ⁅u, v⁆ ∈ wordSpan W (k + 1) k := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro a b u v hj hu hv hab
    rcases eq_or_ne u 0 with rfl | hu0
    · simp
    rcases eq_or_ne v 0 with rfl | hv0
    · simp
    have ha0 := val_ne_zero_of_mem hW (hu.mem hW) hu0
    have hb0 := val_ne_zero_of_mem hW hv hv0
    have hvaln := ZMod.val_lt a
    have hvbn := ZMod.val_lt b
    have hsum : (a + b).val = k := by rw [hab, ZMod.val_natCast_of_lt hkn]
    have hcase := val_add_cases a b
    rw [hsum] at hcase
    rcases lt_trichotomy a.val k with hak | hak | hak
    · -- `u` is a proper bracket
      cases hu with
      | gen ha _ => omega
      | @lie a' c u' x hu' hc hx =>
        have hjb : b.val < k := by omega
        rw [lie_lie]
        refine sub_mem ?_ ?_
        · -- `⁅u', ⁅x, v⁆⁆`
          rcases eq_or_ne ⁅x, v⁆ 0 with h0 | h0
          · simp [h0]
          have hm := hW.lie_mem hx hv
          have hm0 := val_ne_zero_of_mem hW hm h0
          have hd : a' + (c + b) = (k : ZMod n) := by rw [← add_assoc]; exact hab
          rcases lt_trichotomy (c + b).val k with hlt | heq | hgt
          · refine ih (c + b).val ?_ rfl hu' hm hd
            have := val_add_cases c b
            have := ZMod.val_lt c
            omega
          · have hcb : c + b = (k : ZMod n) := by rw [← heq, ZMod.natCast_zmod_val]
            have ha' : a' = 0 := by simpa [hcb] using hd
            have := hu'.mem hW
            rw [ha', hW.zero, mem_bot] at this
            simp [this]
          · rw [← hd]
            rcases eq_or_ne u' 0 with rfl | hu0'
            · simp
            refine lie_mem_wordSpan (mem_wordSpan_of_le ?_ (hu'.mem hW))
              (mem_wordSpan_of_le hgt hm)
            have := val_add_cases a' (c + b)
            rw [hd, ZMod.val_natCast_of_lt hkn] at this
            have := val_ne_zero_of_mem hW (hu'.mem hW) hu0'
            have := ZMod.val_lt a'
            have := ZMod.val_lt (c + b)
            omega
        · -- `⁅x, ⁅u', v⁆⁆`
          rcases eq_or_ne ⁅u', v⁆ 0 with h0 | h0
          · simp [h0]
          have hm := hW.lie_mem (hu'.mem hW) hv
          have hd : c + (a' + b) = (k : ZMod n) := by
            rw [← hab]; abel
          rcases eq_or_lt_of_le hc with hck | hck
          · have hck' : c = (k : ZMod n) := by rw [hck, ZMod.natCast_zmod_val]
            have : a' + b = 0 := by simpa [hck'] using hd
            rw [this, hW.zero, mem_bot] at hm
            exact absurd hm h0
          · rw [← hd]
            refine lie_mem_wordSpan (mem_wordSpan_of_le hck hx) (mem_wordSpan_of_le ?_ hm)
            have := val_add_cases c (a' + b)
            rw [hd, ZMod.val_natCast_of_lt hkn] at this
            have := val_ne_zero_of_mem hW hm h0
            have := ZMod.val_lt c
            have := ZMod.val_lt (a' + b)
            omega
    · have hb : b = 0 := by
        have : a = (k : ZMod n) := by rw [← hak, ZMod.natCast_zmod_val]
        simpa [this] using hab
      simp [hb] at hb0
    · rw [← hab]
      refine lie_mem_wordSpan (mem_wordSpan_of_le hak (hu.mem hW)) (mem_wordSpan_of_le ?_ hv)
      omega

/-- The number of derivations after which the generators have degree at least `k + 1`. -/
theorem exists_iterate_derived_le_wordSpan : ∀ k, k < n → ∃ m, ∀ W : ZMod n → Submodule R L,
    IsClosed W → ∀ c, derived^[m] W c ≤ wordSpan W (k + 1) c := by
  intro k
  induction k with
  | zero =>
    refine fun _ ↦ ⟨0, fun W hW c x hx ↦ ?_⟩
    rcases eq_or_ne x 0 with rfl | h0
    · simp
    exact mem_wordSpan_of_le (Nat.one_le_iff_ne_zero.mpr (val_ne_zero_of_mem hW hx h0)) hx
  | succ k ih =>
    intro hk
    obtain ⟨m, hm⟩ := ih (by omega)
    refine ⟨m + (m + 1), fun W hW c ↦ ?_⟩
    rw [Function.iterate_add_apply]
    set W' := derived^[m + 1] W with hW'def
    have hW' : IsClosed W' := isClosed_iterate_derived hW _
    have hle : ∀ (i : ℕ) (d : ZMod n), derived^[i] W d ≤ W d := by
      intro i
      induction i with
      | zero => exact fun d ↦ le_rfl
      | succ i hi =>
        intro d
        rw [Function.iterate_succ_apply']
        exact (derived_le (isClosed_iterate_derived hW i) d).trans (hi d)
    have hgen : ∀ d : ZMod n, k + 1 ≤ d.val → W' d ≤ wordSpan W (k + 2) d := by
      intro d hd
      rcases eq_or_lt_of_le hd with heq | hlt
      · have hd' : d = ((k + 1 : ℕ) : ZMod n) := by rw [heq, ZMod.natCast_zmod_val]
        subst hd'
        rw [hW'def, Function.iterate_succ_apply']
        refine span_le.mpr ?_
        rintro _ ⟨a, b, hab, x, hx, y, hy, rfl⟩
        have hy' : y ∈ W b := hle m b hy
        change ⁅x, y⁆ ∈ wordSpan W (k + 2) _
        clear hy
        have hx' := hm W hW a hx
        clear hx
        induction hx' using span_induction with
        | mem u hu => exact lie_mem_wordSpan_succ hW hk _ rfl hu hy' hab
        | zero => simp
        | add u v _ _ hu hv => rw [add_lie]; exact add_mem hu hv
        | smul t u _ hu => rw [smul_lie]; exact smul_mem _ t hu
      · exact fun x hx ↦ mem_wordSpan_of_le hlt (hle _ _ hx)
    refine (hm W' hW' c).trans (span_le.mpr fun x hx ↦ ?_)
    induction hx with
    | gen ha h => exact hgen _ ha h
    | lie _ hb h ih => exact lie_mem_wordSpan ih (hgen _ hb h)

end LieAlgebra.ModGraded

namespace LieAlgebra

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

open ModGraded in
/-- **Kreknin's theorem**: a Lie algebra graded by `ZMod n` with no component of degree zero is
solvable. -/
theorem isSolvable_of_zmod_graded {n : ℕ} [NeZero n] (V : ZMod n → Submodule R L)
    (h0 : V 0 = ⊥) (hlie : ∀ {a b : ZMod n} {x y : L}, x ∈ V a → y ∈ V b → ⁅x, y⁆ ∈ V (a + b))
    (htop : ⨆ a, V a = ⊤) : IsSolvable L := by
  have hV : IsClosed V := ⟨h0, hlie⟩
  obtain ⟨m, hm⟩ := exists_iterate_derived_le_wordSpan (R := R) (L := L) (n - 1)
    (Nat.sub_lt (Nat.pos_of_neZero n) one_pos)
  rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n))] at hm
  have hbot : ∀ c, derived^[m] V c = ⊥ := fun c ↦ eq_bot_iff.mpr <| (hm V hV c).trans <|
    span_le.mpr fun x hx ↦ False.elim <| by
      induction hx with
      | gen h _ => exact (ZMod.val_lt _).not_ge h
      | lie _ _ _ ih => exact ih
  have hds : ∀ i, (derivedSeries R L i).toSubmodule ≤ ⨆ c, derived^[i] V c := by
    intro i
    induction i with
    | zero => simp [htop]
    | succ i ih =>
      rw [derivedSeries_def, derivedSeriesOfIdeal_succ, ← derivedSeries_def,
        LieSubmodule.lieIdeal_oper_eq_linear_span', span_le]
      rintro _ ⟨x, hx, y, hy, rfl⟩
      rw [SetLike.mem_coe]
      have hx' := ih hx
      have hy' := ih hy
      clear hx hy
      induction hx' using Submodule.iSup_induction' with
      | zero => simp
      | add u v _ _ hu hv => rw [add_lie]; exact add_mem hu hv
      | mem a u hu =>
        induction hy' using Submodule.iSup_induction' with
        | zero => simp
        | add v w _ _ hv hw => rw [lie_add]; exact add_mem hv hw
        | mem b v hv =>
          refine Submodule.mem_iSup_of_mem (a + b) ?_
          rw [Function.iterate_succ_apply']
          exact lie_mem_derived hu hv
  refine IsSolvable.mk (R := R) (k := m) ?_
  rw [← LieSubmodule.toSubmodule_eq_bot]
  exact eq_bot_iff.mpr ((hds m).trans (iSup_le fun c ↦ (hbot c).le))

end LieAlgebra

namespace Units

/-- A finite set of units of a field different from one is separated from one by a homomorphism
from the subgroup that it generates to a finite cyclic group. -/
theorem exists_hom_zmod_ne_zero {K : Type*} [Field K] (S : Finset Kˣ) (h1 : (1 : Kˣ) ∉ S) :
    ∃ (N : ℕ) (_ : NeZero N) (χ : Subgroup.closure (S : Set Kˣ) →* Multiplicative (ZMod N)),
      ∀ (t : Kˣ) (ht : t ∈ S), χ ⟨t, Subgroup.subset_closure ht⟩ ≠ 1 := by
  classical
  set G := Subgroup.closure (S : Set Kˣ)
  have : Group.FG G := Group.closure_finset_fg S
  obtain ⟨m, ι, _, p, hp, e, ⟨f⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod (Additive G)
  have : ∀ i, NeZero (p i ^ e i) := fun i ↦ ⟨(pow_pos (hp i).pos _).ne'⟩
  -- the projection to the torsion part, whose image is cyclic
  let D := DirectSum ι fun i ↦ ZMod (p i ^ e i)
  let j : D →+ Additive G := f.symm.toAddMonoidHom.comp (AddMonoidHom.inr _ D)
  let τ : G →* G := MonoidHom.toAdditive.symm <|
    j.comp ((AddMonoidHom.snd _ D).comp f.toAddMonoidHom)
  have : Finite τ.range := by
    have : Finite D :=
      Finite.of_equiv _ (DirectSum.addEquivProd fun i ↦ ZMod (p i ^ e i)).toEquiv.symm
    refine Set.Finite.to_subtype ((Set.finite_range fun d : D ↦ Additive.toMul (j d)).subset ?_)
    rintro _ ⟨x, rfl⟩
    exact ⟨_, rfl⟩
  have : IsCyclic τ.range :=
    isCyclic_of_injective_ringHom
      ({ toFun := fun x ↦ ((x.1.1 : Kˣ) : K)
         map_one' := by simp
         map_mul' := by simp } : τ.range →* K)
      fun x y h ↦ Subtype.ext (Subtype.ext (Units.ext h))
  set n := Nat.card τ.range
  have : NeZero n := ⟨Nat.card_pos.ne'⟩
  let θ : G →* Multiplicative (ZMod n) :=
    (zmodCyclicMulEquiv (inferInstance : IsCyclic τ.range)).symm.toMonoidHom.comp τ.rangeRestrict
  -- a linear form on the free part
  let v : G → (Fin m →₀ ℤ) := fun x ↦ (f (Additive.ofMul x)).1
  let q : G → Polynomial ℤ := fun x ↦ ∑ i : Fin m, Polynomial.monomial i.1 (v x i)
  have hq : ∀ x, v x ≠ 0 → q x ≠ 0 := by
    intro x hx hq
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hx
    have hc := congrArg (Polynomial.coeff · i.1) hq
    simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Fin.val_inj,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, Polynomial.coeff_zero] at hc
    exact hi hc
  let T : Finset G := (S.attach.image fun t ↦ ⟨t.1, Subgroup.subset_closure t.2⟩).filter
    fun x ↦ v x ≠ 0
  obtain ⟨B, hB⟩ := Infinite.exists_notMem_finset (∏ x ∈ T, q x).roots.toFinset
  have hprod : ∏ x ∈ T, q x ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun x hx ↦ hq x (Finset.mem_filter.mp hx).2
  have hB' : ∀ x ∈ T, (q x).eval B ≠ 0 := by
    intro x hx h0
    refine hB (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hprod).mpr ?_))
    rw [Polynomial.IsRoot, Polynomial.eval_prod]
    exact Finset.prod_eq_zero hx h0
  let c : G →* Multiplicative ℤ := AddMonoidHom.toMultiplicativeRight <|
    ((Finsupp.liftAddHom fun i : Fin m ↦ zmultiplesHom ℤ (B ^ i.1)).comp
      (AddMonoidHom.fst _ D)).comp f.toAddMonoidHom
  have hc : ∀ x, Multiplicative.toAdd (c x) = (q x).eval B := by
    intro x
    change Finsupp.liftAddHom (fun i : Fin m ↦ zmultiplesHom ℤ (B ^ i.1)) (v x) = _
    rw [Finsupp.liftAddHom_apply, Finsupp.sum_fintype _ _ (fun i ↦ by simp)]
    simp [q, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
  -- a prime separating everything
  obtain ⟨P, hPle, hP⟩ := Nat.exists_infinite_primes (n + 1 + T.sup fun x ↦ ((q x).eval B).natAbs)
  have : NeZero P := ⟨hP.pos.ne'⟩
  have hcop : n.Coprime P :=
    ((Nat.Prime.coprime_iff_not_dvd hP).mpr fun h ↦ by
      have := Nat.le_of_dvd (Nat.pos_of_neZero n) h
      omega).symm
  let e' : ZMod n × ZMod P ≃+ ZMod (n * P) := (ZMod.chineseRemainder hcop).symm.toAddEquiv
  let χ : G →* Multiplicative (ZMod (n * P)) :=
    { toFun := fun x ↦ Multiplicative.ofAdd
        (e' (Multiplicative.toAdd (θ x), ((Multiplicative.toAdd (c x) : ℤ) : ZMod P)))
      map_one' := by simp [Prod.mk_zero_zero]
      map_mul' := fun x y ↦ by
        rw [← ofAdd_add, ← map_add, Prod.mk_add_mk, map_mul θ, map_mul c, toAdd_mul, toAdd_mul,
          Int.cast_add] }
  refine ⟨n * P, inferInstance, χ, fun t ht hχ ↦ ?_⟩
  set x : G := ⟨t, Subgroup.subset_closure ht⟩
  have h0 : e' (Multiplicative.toAdd (θ x), ((Multiplicative.toAdd (c x) : ℤ) : ZMod P)) = 0 :=
    congrArg Multiplicative.toAdd hχ
  rw [map_eq_zero_iff e' e'.injective, Prod.mk_eq_zero] at h0
  have hτ : τ x = 1 := by
    have h : (zmodCyclicMulEquiv (inferInstance : IsCyclic τ.range)).symm (τ.rangeRestrict x) = 1 :=
      Multiplicative.toAdd.injective h0.1
    exact congrArg Subtype.val
      ((map_eq_one_iff _ (MulEquiv.injective _)).mp h)
  have hv : v x = 0 := by
    by_contra hv
    have hxT : x ∈ T :=
      Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨⟨t, ht⟩, Finset.mem_attach _ _, rfl⟩, hv⟩
    have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ P).mp h0.2
    rw [hc] at hdvd
    have hle : ((q x).eval B).natAbs ≤ T.sup fun y ↦ ((q y).eval B).natAbs :=
      Finset.le_sup (f := fun y ↦ ((q y).eval B).natAbs) hxT
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr (hB' x hxT)) (Int.natCast_dvd.mp hdvd)
    omega
  have hz : (f (Additive.ofMul x)).2 = 0 := by
    have h : j (f (Additive.ofMul x)).2 = 0 := Additive.toMul.injective hτ
    simpa [j, Prod.ext_iff] using h
  have : x = 1 := by
    have : f (Additive.ofMul x) = 0 := Prod.ext hv hz
    simpa using this
  exact h1 (by rwa [show t = 1 from congrArg Subtype.val this] at ht)

end Units

namespace LieAlgebra

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-- A Lie algebra graded multiplicatively by finitely many nonzero scalars, none of them equal to
one, is solvable. -/
theorem isSolvable_of_scalar_graded (S : Finset Kˣ) (h1 : (1 : Kˣ) ∉ S) (V : Kˣ → Submodule K L)
    (hV : ∀ t ∉ S, V t = ⊥)
    (hlie : ∀ {a b : Kˣ} {x y : L}, x ∈ V a → y ∈ V b → ⁅x, y⁆ ∈ V (a * b))
    (htop : ⨆ t, V t = ⊤) : IsSolvable L := by
  obtain ⟨N, _, χ, hχ⟩ := Units.exists_hom_zmod_ne_zero S h1
  let deg : S → ZMod N := fun t ↦ Multiplicative.toAdd (χ ⟨t.1, Subgroup.subset_closure t.2⟩)
  refine isSolvable_of_zmod_graded (fun i ↦ ⨆ t : {t : S // deg t = i}, V t.1.1) ?_ ?_ ?_
  · refine iSup_eq_bot.mpr fun t ↦ absurd t.2 fun h ↦ hχ t.1.1 t.1.2 ?_
    exact Multiplicative.toAdd.injective h
  · intro a b x y hx hy
    induction hx using Submodule.iSup_induction' with
    | zero => simp
    | add u v _ _ hu hv => rw [add_lie]; exact add_mem hu hv
    | mem s u hu =>
      induction hy using Submodule.iSup_induction' with
      | zero => simp
      | add v w _ _ hv hw => rw [lie_add]; exact add_mem hv hw
      | mem t v hv =>
        have h := hlie hu hv
        by_cases hmem : s.1.1 * t.1.1 ∈ S
        · refine Submodule.mem_iSup_of_mem ⟨⟨_, hmem⟩, ?_⟩ h
          refine Eq.trans ?_ (congrArg₂ (· + ·) s.2 t.2)
          exact congrArg Multiplicative.toAdd
            (map_mul χ ⟨s.1.1, Subgroup.subset_closure s.1.2⟩
              ⟨t.1.1, Subgroup.subset_closure t.1.2⟩)
        · rw [hV _ hmem, Submodule.mem_bot] at h
          simp [h]
  · refine eq_top_iff.mpr (htop ▸ iSup_le fun t ↦ ?_)
    by_cases ht : t ∈ S
    · exact le_trans (le_iSup (fun s : {s : S // deg s = deg ⟨t, ht⟩} ↦ V s.1.1) ⟨⟨t, ht⟩, rfl⟩)
        (le_iSup (fun i ↦ ⨆ s : {s : S // deg s = i}, V s.1.1) _)
    · simp [hV t ht]

end LieAlgebra
