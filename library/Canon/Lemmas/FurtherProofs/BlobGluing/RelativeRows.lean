/-
Augmented bicomplexes of modules with rows that are exact on a part.
-/
import Canon.Lemmas.FieldTheoryResults.BlobGluing.ExactRows

/-!
# Augmented bicomplexes with rows that are exact on a part

For a bicomplex `K` in two degrees `(q, m)` of natural numbers and a map `D` from its total
complex to a complex `C` that is zero for `m > 0`, let the rows augmented by `D` be exact on parts
`S` of `K` and `G` of `C`.  If elements whose differential lies in these parts can be moved there
in the columns of `K` and in `C`, then `D` is a quasi-isomorphism: elements of the total complex
are moved into the parts from large `m` to small, and then cycles in the kernel to larger `m`
until none is left.

## Main results

* `FurtherProofs.BlobGluing.quasiIso_of_exact_parts`
-/

open CategoryTheory Limits HomologicalComplex₂ FieldTheoryResults.BlobGluing

universe v u

noncomputable section

namespace FurtherProofs.BlobGluing

variable {R : Type u} [CommRing R]
  (K : HomologicalComplex₂ (ModuleCat.{v} R) (ComplexShape.down ℕ) (ComplexShape.down ℕ))
  [K.HasTotal (ComplexShape.down ℕ)]

/-- A component away from the total degree vanishes. -/
theorem rowComponent_eq_zero {n q m : ℕ} (h : q + m ≠ n)
    (x : (K.total (ComplexShape.down ℕ)).X n) : rowComponent K n q m x = 0 := by
  have e : rowComponent K n q m = 0 := total.hom_ext _ fun i j hij => by
    rw [rowComponent, ι_totalDesc, comp_zero, dif_neg]
    rintro ⟨rfl, rfl⟩
    exact h hij
  exact congr($e x)

/-- The components of the differential. -/
theorem rowComponent_d {n q m : ℕ} (h : q + m = n) (x : (K.total (ComplexShape.down ℕ)).X (n + 1)) :
    rowComponent K n q m ((K.total (ComplexShape.down ℕ)).d (n + 1) n x) =
      ComplexShape.ε₁ (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ) (q + 1, m) •
          (K.d (q + 1) q).f m (rowComponent K (n + 1) (q + 1) m x) +
        ComplexShape.ε₂ (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ)
          (q, m + 1) • (K.X q).d (m + 1) m (rowComponent K (n + 1) q (m + 1) x) := by
  have e : (K.total (ComplexShape.down ℕ)).d (n + 1) n ≫ rowComponent K n q m =
      ComplexShape.ε₁ (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ) (q + 1, m) •
          (rowComponent K (n + 1) (q + 1) m ≫ (K.d (q + 1) q).f m) +
        ComplexShape.ε₂ (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ)
          (q, m + 1) • (rowComponent K (n + 1) q (m + 1) ≫ (K.X q).d (m + 1) m) := by
    refine total.hom_ext _ fun i j hij => ?_
    have hij' : i + j = n + 1 := hij
    rw [total_d, Preadditive.add_comp, Preadditive.comp_add, ι_D₁_assoc, ι_D₂_assoc,
      Preadditive.comp_add, Linear.comp_units_smul, Linear.comp_units_smul]
    congr 1
    · rcases i with _ | i
      · rw [K.d₁_eq_zero (ComplexShape.down ℕ) 0 j n (by simp)]
        simp [rowComponent]
      · rw [K.d₁_eq (ComplexShape.down ℕ) (i₁' := i) (by simp) j n (by show i + j = n; omega)]
        by_cases hc : i = q ∧ j = m
        · obtain ⟨rfl, rfl⟩ := hc
          simp [rowComponent]
        · simp [rowComponent, hc]
    · rcases j with _ | j
      · rw [K.d₂_eq_zero (ComplexShape.down ℕ) i 0 n (by simp)]
        simp [rowComponent]
      · rw [K.d₂_eq (ComplexShape.down ℕ) i (i₂' := j) (by simp) n (by show i + j = n; omega)]
        by_cases hc : i = q ∧ j = m
        · obtain ⟨rfl, rfl⟩ := hc
          simp [rowComponent]
        · simp [rowComponent, hc]
  exact congr($e x)

variable (S : ∀ q m, Submodule R ((K.X q).X m))

/-- The elements whose components lie in given submodules. -/
def partsIn (n : ℕ) : Submodule R ((K.total (ComplexShape.down ℕ)).X n) :=
  ⨅ q, ⨅ m, (S q m).comap (rowComponent K n q m).hom

variable {K S} {C : ChainComplex (ModuleCat.{v} R) ℕ} (D : K.total (ComplexShape.down ℕ) ⟶ C)

theorem mem_partsIn {n : ℕ} {x : (K.total (ComplexShape.down ℕ)).X n} :
    x ∈ partsIn K S n ↔ ∀ q m, q + m = n → rowComponent K n q m x ∈ S q m := by
  simp only [partsIn, Submodule.mem_iInf, Submodule.mem_comap]
  refine forall₂_congr fun q m => ⟨fun h _ => h, fun h => ?_⟩
  by_cases hn : q + m = n
  · exact h hn
  · exact (rowComponent_eq_zero K hn x).symm ▸ zero_mem _

theorem ιTotal_mem_partsIn {n q m : ℕ} (h : q + m = n) {y : (K.X q).X m} (hy : y ∈ S q m) :
    K.ιTotal (ComplexShape.down ℕ) q m n h y ∈ partsIn K S n := by
  refine mem_partsIn.2 fun i j hij => ?_
  by_cases hj : j = m
  · obtain rfl : i = q := by omega
    subst hj
    rwa [rowComponent_self]
  · rw [rowComponent_ne K h (Ne.symm hj)]
    exact zero_mem _

theorem units_smul_mem {M : Type*} [AddCommGroup M] [Module R M] {p : Submodule R M} {ε : ℤˣ}
    {x : M} : ε • x ∈ p ↔ x ∈ p :=
  ⟨fun h => by
    have := zsmul_mem h (ε : ℤ)
    rwa [← Units.smul_def, smul_smul, Int.units_mul_self, one_smul] at this, fun h => zsmul_mem h _⟩

variable (hS₁ : ∀ q m, ∀ z ∈ S (q + 1) m, (K.d (q + 1) q).f m z ∈ S q m)
  (hS₂ : ∀ q m, ∀ z ∈ S q (m + 1), (K.X q).d (m + 1) m z ∈ S q m)

include hS₁ hS₂ in
theorem d_mem_partsIn {n : ℕ} {x : (K.total (ComplexShape.down ℕ)).X (n + 1)}
    (hx : x ∈ partsIn K S (n + 1)) :
    (K.total (ComplexShape.down ℕ)).d (n + 1) n x ∈ partsIn K S n := by
  refine mem_partsIn.2 fun q m h => ?_
  rw [rowComponent_d K h]
  exact add_mem (units_smul_mem.2 (hS₁ q m _ (mem_partsIn.1 hx _ _ (by omega))))
    (units_smul_mem.2 (hS₂ q m _ (mem_partsIn.1 hx _ _ (by omega))))

include hS₂ in
/-- Elements whose differential lies in the parts can be moved into the parts, if this is so in
each column. -/
theorem exists_sub_d_mem_partsIn
    (hcol : ∀ q m (z : (K.X q).X m), (K.d q (q - 1)).f m z ∈ S (q - 1) m →
      ∃ w, z - (K.d (q + 1) q).f m w ∈ S q m) {n : ℕ} :
    ∀ (l : ℕ) (x : (K.total (ComplexShape.down ℕ)).X n),
      (∀ q m, q + m = n → l ≤ m → rowComponent K n q m x ∈ S q m) →
      (K.total (ComplexShape.down ℕ)).d n (n - 1) x ∈ partsIn K S (n - 1) →
        ∃ y, x - (K.total (ComplexShape.down ℕ)).d (n + 1) n y ∈ partsIn K S n := by
  intro l
  induction l with
  | zero =>
    intro x hx _
    exact ⟨0, by
      rw [map_zero, sub_zero]
      exact mem_partsIn.2 fun q m h => hx q m h (Nat.zero_le m)⟩
  | succ l ih =>
    intro x hx hdx
    by_cases hl : l ≤ n
    · obtain ⟨q, hq⟩ : ∃ q, q + l = n := ⟨n - l, by omega⟩
      obtain ⟨w, hw⟩ := hcol q l (rowComponent K n q l x) (by
        rcases q with _ | q
        · rw [K.shape _ _ (by simp)]
          exact zero_mem _
        · obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
          have h := mem_partsIn.1 hdx q l (by omega)
          rw [show n + 1 - 1 = n from rfl, rowComponent_d K (by omega)] at h
          exact units_smul_mem.1 ((Submodule.add_mem_iff_left _
            (units_smul_mem.2 (hS₂ q l _ (hx q (l + 1) (by omega) le_rfl)))).1 h))
      let ε := ComplexShape.ε₁ (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ)
        (q + 1, l)
      let y := K.ιTotal (ComplexShape.down ℕ) (q + 1) l (n + 1) (by show q + 1 + l = n + 1; omega)
        (ε • w)
      have hy : ∀ i j, j ≠ l → rowComponent K (n + 1) i j y = 0 := fun i j h =>
        rowComponent_ne K _ (Ne.symm h) _
      obtain ⟨y', hy'⟩ := ih (x - (K.total (ComplexShape.down ℕ)).d (n + 1) n y)
        (fun i j hij hlj => by
          rw [map_sub, rowComponent_d K hij, hy i (j + 1) (by omega), map_zero, smul_zero, add_zero]
          rcases hlj.eq_or_lt with rfl | h
          · obtain rfl : i = q := by omega
            rw [rowComponent_self, Units.smul_def ε w, map_zsmul, Units.smul_def, smul_smul,
              Int.units_coe_mul_self, one_smul]
            exact hw
          · rw [hy (i + 1) j (by omega), map_zero, smul_zero, sub_zero]
            exact hx i j hij h)
        (by
          have hdd : (K.total (ComplexShape.down ℕ)).d n (n - 1)
              ((K.total (ComplexShape.down ℕ)).d (n + 1) n y) = 0 :=
            congr($((K.total (ComplexShape.down ℕ)).d_comp_d (n + 1) n (n - 1)) y)
          rwa [map_sub, hdd, sub_zero])
      exact ⟨y + y', by rwa [map_add, ← sub_sub]⟩
    · exact ih x (fun q m h _ => hx q m h (by omega)) hdx

variable
  (hD : ∀ q m n (h : q + (m + 1) = n), K.ιTotal (ComplexShape.down ℕ) q (m + 1) n h ≫ D.f n = 0)
  (hrow : ∀ q m, ∀ z ∈ S q (m + 1), (K.X q).d (m + 1) m z = 0 →
    ∃ w ∈ S q (m + 2), (K.X q).d (m + 2) (m + 1) w = z)
  (hker : ∀ q, ∀ z ∈ S q 0, rowAugmentation D q z = 0 → ∃ w ∈ S q 1, (K.X q).d 1 0 w = z)

include hS₁ hS₂ hD hrow hker in
/-- A cycle killed by `D` whose components below `m` vanish is a boundary of an element killed
by `D`. -/
theorem exists_d_eq_of_kernel_parts {n : ℕ} : ∀ (l m : ℕ), m + l = n + 1 → ∀ x ∈ partsIn K S n,
    (K.total (ComplexShape.down ℕ)).d n (n - 1) x = 0 → D.f n x = 0 →
      (∀ q j, j < m → rowComponent K n q j x = 0) →
        ∃ y ∈ partsIn K S (n + 1), (K.total (ComplexShape.down ℕ)).d (n + 1) n y = x ∧
          D.f (n + 1) y = 0 := by
  intro l
  induction l with
  | zero =>
    intro m hm x _ _ _ hlow
    exact ⟨0, zero_mem _, by
      rw [map_zero]
      exact (eq_zero_of_rowComponent K x fun q j h => hlow q j (by omega)).symm, map_zero _⟩
  | succ l ih =>
    intro m hm x hxS hx hDx hlow
    obtain ⟨q, hq⟩ : ∃ q, q + m = n := ⟨n - m, by omega⟩
    -- the lowest component is a cycle of its augmented row
    obtain ⟨w, hwS, hw⟩ : ∃ w ∈ S q (m + 1), (K.X q).d (m + 1) m w = rowComponent K n q m x := by
      rcases m with _ | m
      · refine hker q _ (mem_partsIn.1 hxS _ _ hq) ?_
        obtain rfl : q = n := by omega
        rw [← D_apply D hD, hDx]
      · refine hrow q m _ (mem_partsIn.1 hxS _ _ hq) ?_
        obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
        have h := rowComponent_d K (show q + m = n by omega) x
        rw [show (K.total (ComplexShape.down ℕ)).d (n + 1) n x = 0 from hx, map_zero,
          hlow _ _ (Nat.lt_succ_self m), map_zero, smul_zero, zero_add] at h
        exact (smul_eq_zero_iff_eq _).1 h.symm
    let ε := ComplexShape.ε₂ (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ)
      (q, m + 1)
    have hqm : q + (m + 1) = n + 1 := by omega
    let z := K.ιTotal (ComplexShape.down ℕ) q (m + 1) (n + 1) hqm (ε • w)
    have hzS : z ∈ partsIn K S (n + 1) := ιTotal_mem_partsIn hqm (units_smul_mem.2 hwS)
    have hDz : D.f (n + 1) z = 0 := congr($(hD q m (n + 1) hqm) (ε • w))
    have hz : ∀ i j, j ≠ m + 1 → rowComponent K (n + 1) i j z = 0 := fun i j h =>
      rowComponent_ne K _ (Ne.symm h) _
    obtain ⟨y, hyS, hy, hDy⟩ := ih (m + 1) (by omega)
      (x - (K.total (ComplexShape.down ℕ)).d (n + 1) n z)
      (sub_mem hxS (d_mem_partsIn hS₁ hS₂ hzS))
      (by
        have hdd : (K.total (ComplexShape.down ℕ)).d n (n - 1)
            ((K.total (ComplexShape.down ℕ)).d (n + 1) n z) = 0 :=
          congr($((K.total (ComplexShape.down ℕ)).d_comp_d (n + 1) n (n - 1)) z)
        rw [map_sub, hx, hdd, sub_zero])
      (by
        have := congr($(D.comm (n + 1) n) z)
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at this
        rw [map_sub, hDx, ← this, hDz, map_zero, sub_zero])
      (fun i j hj => by
        by_cases hij : i + j = n
        · rw [map_sub, rowComponent_d K hij, hz (i + 1) j (by omega), map_zero, smul_zero, zero_add]
          rcases (Nat.lt_succ_iff.1 hj).lt_or_eq with hj' | rfl
          · rw [hlow _ _ hj', hz i (j + 1) (by omega), map_zero, smul_zero, sub_zero]
          · obtain rfl : i = q := by omega
            rw [rowComponent_self, Units.smul_def ε w, map_zsmul, Units.smul_def, smul_smul,
              Int.units_coe_mul_self, one_smul, hw, sub_self]
        · exact rowComponent_eq_zero K hij _)
    exact ⟨y + z, add_mem hyS hzS, by rw [map_add, hy, sub_add_cancel],
      by rw [map_add, hDy, hDz, add_zero]⟩

include hS₁ hS₂ hD hrow hker in
/-- **Exact rows.** A map out of the total complex that vanishes for `m > 0` and augments every
row to one that is exact on given parts is a quasi-isomorphism, if elements whose differential
lies in the parts can be moved there in each column and in the target. -/
theorem quasiIso_of_exact_parts (G : ∀ q, Submodule R (C.X q))
    (hcol : ∀ q m (z : (K.X q).X m), (K.d q (q - 1)).f m z ∈ S (q - 1) m →
      ∃ w, z - (K.d (q + 1) q).f m w ∈ S q m)
    (hC : ∀ q (b : C.X q), C.d q (q - 1) b ∈ G (q - 1) → ∃ w, b - C.d (q + 1) q w ∈ G q)
    (hSG : ∀ q, ∀ z ∈ S q 0, rowAugmentation D q z ∈ G q)
    (hsurj : ∀ q, ∀ b ∈ G q, ∃ z ∈ S q 0, rowAugmentation D q z = b) : QuasiIso D := by
  have lift : ∀ n, ∀ b ∈ G n, ∃ w ∈ partsIn K S n, D.f n w = b := fun n b hb => by
    obtain ⟨v, hv, hvb⟩ := hsurj n b hb
    exact ⟨K.ιTotal (ComplexShape.down ℕ) n 0 n rfl v, ιTotal_mem_partsIn (Nat.add_zero n) hv, hvb⟩
  have comm : ∀ i j (w : (K.total (ComplexShape.down ℕ)).X i), C.d i j (D.f i w) =
      D.f j ((K.total (ComplexShape.down ℕ)).d i j w) :=
    fun i j w => congr($(D.comm i j) w)
  have dd : ∀ i j l (w : (K.total (ComplexShape.down ℕ)).X i),
      (K.total (ComplexShape.down ℕ)).d j l ((K.total (ComplexShape.down ℕ)).d i j w) = 0 :=
    fun i j l w => congr($((K.total (ComplexShape.down ℕ)).d_comp_d i j l) w)
  have ddC : ∀ i j l (b : C.X i), C.d j l (C.d i j b) = 0 :=
    fun i j l b => congr($(C.d_comp_d i j l) b)
  have acyclic : ∀ n, ∀ x ∈ partsIn K S n, (K.total (ComplexShape.down ℕ)).d n (n - 1) x = 0 →
      D.f n x = 0 → ∃ y, (K.total (ComplexShape.down ℕ)).d (n + 1) n y = x ∧ D.f (n + 1) y = 0 :=
    fun n x hxS hx hDx => by
      obtain ⟨y, -, hy⟩ :=
        exists_d_eq_of_kernel_parts D hS₁ hS₂ hD hrow hker (n + 1) 0 (by omega) x hxS
        hx hDx fun _ j hj => absurd hj (Nat.not_lt_zero j)
      exact ⟨y, hy⟩
  have hDG : ∀ n, ∀ x ∈ partsIn K S n, D.f n x ∈ G n := fun n x hx => by
    rw [D_apply D hD]
    exact hSG n _ (mem_partsIn.1 hx _ _ rfl)
  rw [quasiIso_iff]
  intro n
  rw [HomologicalComplex.moduleCat_quasiIsoAt_iff D (n + 1) n (n - 1) (by simp) (by
    rcases n with _ | n <;> simp)]
  refine ⟨fun z hz => ?_, fun x b hx hb => ?_⟩
  · obtain ⟨w, hw⟩ := hC n z (by rw [hz]; exact zero_mem _)
    obtain ⟨v, hvS, hv⟩ := lift n _ hw
    rcases n with _ | n
    · refine ⟨v, w, ?_, ?_⟩
      · rw [(K.total (ComplexShape.down ℕ)).shape _ _ (by simp)]
        rfl
      · rw [hv, sub_add_cancel]
    · obtain ⟨y, hy, hDy⟩ := acyclic n ((K.total (ComplexShape.down ℕ)).d (n + 1) n v)
        (d_mem_partsIn hS₁ hS₂ hvS) (dd _ _ _ v)
        (by rw [← comm, hv, map_sub, ddC, sub_zero]; exact hz)
      refine ⟨v - y, w, ?_, ?_⟩
      · show (K.total (ComplexShape.down ℕ)).d (n + 1) n (v - y) = 0
        rw [map_sub, hy, sub_self]
      · rw [map_sub, hv, hDy, sub_zero, sub_add_cancel]
  · obtain ⟨y, hy⟩ := exists_sub_d_mem_partsIn hS₂ hcol (n + 1) x
      (fun q m h hm => absurd hm (by omega)) (by rw [hx]; exact zero_mem _)
    have hxy : D.f n (x - (K.total (ComplexShape.down ℕ)).d (n + 1) n y) =
        C.d (n + 1) n (b - D.f (n + 1) y) := by
      rw [map_sub, map_sub, hb, comm]
    obtain ⟨w, hw⟩ := hC (n + 1) (b - D.f (n + 1) y) (by
      rw [show n + 1 - 1 = n from rfl, ← hxy]
      exact hDG n _ hy)
    obtain ⟨v, hvS, hv⟩ := lift (n + 1) _ hw
    obtain ⟨y', hy', -⟩ := acyclic n (x - (K.total (ComplexShape.down ℕ)).d (n + 1) n y -
      (K.total (ComplexShape.down ℕ)).d (n + 1) n v) (sub_mem hy (d_mem_partsIn hS₁ hS₂ hvS))
      (by rw [map_sub, map_sub, hx, dd, dd, sub_zero, sub_zero])
      (by rw [map_sub, hxy, ← comm, hv, map_sub _ _ (C.d _ _ w), ddC, sub_zero, sub_self])
    exact ⟨y' + v + y, by rw [map_add, map_add, hy']; abel⟩

end FurtherProofs.BlobGluing

end
