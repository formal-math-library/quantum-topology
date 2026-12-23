/-
A first factor of zero rows.
-/
import Canon.Lemmas.FoamCategories.Comparison.FactorLists
import Canon.Lemmas.FoamCategories.Comparison.KoszulHead
import Canon.Lemmas.FoamCategories.Comparison.RowsFactor

/-!
# A factor of zero rows

A Koszul factor all of whose rows are zero is a free module with zero differential, so the
tensor product with it is a sum of shifted copies of the product of the other factors, one for
each set of rows, and so is its homology.

* `FoamCat.nonempty_cycleHomologyPiEquiv`: homology of a sum with signed differentials.
* `FoamCat.ColouredKR.totalHomology_zeroHead`: **the homology with a factor of zero rows**.
-/

noncomputable section

namespace FoamCat

section Pi

variable {k M M' ι : Type*} [CommRing k] [AddCommGroup M] [Module k M] [AddCommGroup M']
  [Module k M'] {d δ : M →ₗ[k] M} {d' δ' : M' →ₗ[k] M'} {p₀ p : Submodule k M}
  {q₀ q : ι → Submodule k M'}

/-- **The homology of a sum of copies**, in which the differential may change by units, is the
product of their homologies. -/
theorem nonempty_cycleHomologyPiEquiv (π : ι → M →ₗ[k] M')
    (hπ : Function.Bijective fun x s => π s x) (u : ι → kˣ)
    (hd : ∀ s x, π s (d x) = (u s : k) • d' (π s x)) (hδ : ∀ s x, π s (δ x) = δ' (π s x))
    (hp : ∀ x, x ∈ p ↔ ∀ s, π s x ∈ q s) (hp₀ : ∀ x, x ∈ p₀ ↔ ∀ s, π s x ∈ q₀ s) :
    Nonempty (cycleHomology d δ p₀ p ≃ₗ[k] ∀ s, cycleHomology d' δ' (q₀ s) (q s)) := by
  have hext : ∀ {x y : M}, (∀ s, π s x = π s y) → x = y := fun h => hπ.1 (funext h)
  have hker : ∀ x, x ∈ LinearMap.ker d ↔ ∀ s, π s x ∈ LinearMap.ker d' := fun x => by
    simp only [LinearMap.mem_ker]
    refine ⟨fun h s => ?_, fun h => hext fun s => by rw [hd, h, smul_zero, map_zero]⟩
    have e := hd s x
    rw [h, map_zero] at e
    simpa [smul_smul] using congrArg (fun y => ((u s)⁻¹ : kˣ).val • y) e.symm
  have hrange : ∀ x, x ∈ LinearMap.range d ↔ ∀ s, π s x ∈ LinearMap.range d' := fun x => by
    refine ⟨fun ⟨z, hz⟩ s => ⟨(u s : k) • π s z, by rw [map_smul, ← hd, hz]⟩, fun h => ?_⟩
    choose w hw using h
    obtain ⟨z, hz⟩ := hπ.2 fun s => ((u s)⁻¹ : kˣ).val • w s
    refine ⟨z, hext fun s => ?_⟩
    rw [hd, show π s z = _ from congrFun hz s, map_smul, smul_smul, Units.mul_inv, one_smul, hw]
  set B := LinearMap.range d ⊔ (p₀ ⊓ LinearMap.ker d).map δ
  set B' := fun s => LinearMap.range d' ⊔ (q₀ s ⊓ LinearMap.ker d').map δ'
  set Z := p ⊓ LinearMap.ker d ⊓ (LinearMap.range d).comap δ
  set Z' := fun s => q s ⊓ LinearMap.ker d' ⊓ (LinearMap.range d').comap δ'
  have hZ : ∀ x, x ∈ Z ↔ ∀ s, π s x ∈ Z' s := fun x => by
    simp only [Z, Z', Submodule.mem_inf, Submodule.mem_comap, hp, hker, hrange, hδ]
    exact ⟨fun h s => ⟨⟨h.1.1 s, h.1.2 s⟩, h.2 s⟩,
      fun h => ⟨⟨fun s => (h s).1.1, fun s => (h s).1.2⟩, fun s => (h s).2⟩⟩
  have hB : ∀ x, x ∈ B ↔ ∀ s, π s x ∈ B' s := fun x => by
    refine ⟨fun hx s => ?_, fun h => ?_⟩
    · obtain ⟨w, hw, v, ⟨y, ⟨hy, hyk⟩, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hx
      rw [map_add, hδ]
      exact Submodule.add_mem_sup ((hrange w).1 hw s)
        ⟨π s y, ⟨(hp₀ y).1 hy s, (hker y).1 hyk s⟩, rfl⟩
    · choose w hw v hv hwv using fun s => Submodule.mem_sup.1 (h s)
      choose y hy hyv using hv
      obtain ⟨z, hz⟩ := hπ.2 y
      have hzs : ∀ s, π s z = y s := congrFun hz
      rw [← sub_add_cancel x (δ z)]
      exact Submodule.add_mem_sup
        ((hrange _).2 fun s => by
          rw [map_sub, hδ, hzs, hyv, ← hwv, add_sub_cancel_right]
          exact hw s)
        ⟨z, ⟨(hp₀ z).2 fun s => hzs s ▸ (hy s).1, (hker z).2 fun s => hzs s ▸ (hy s).2⟩, rfl⟩
  let g : Z →ₗ[k] Z.map B.mkQ := B.mkQ.submoduleMap Z
  let f : Z →ₗ[k] ∀ s, (Z' s).map (B' s).mkQ := LinearMap.pi fun s =>
    ((B' s).mkQ.submoduleMap (Z' s)) ∘ₗ
      LinearMap.codRestrict (Z' s) (π s ∘ₗ Z.subtype) fun x => (hZ x.1).1 x.2 s
  have hg : Function.Surjective g := LinearMap.submoduleMap_surjective _ _
  have hf : Function.Surjective f := fun y => by
    choose c hc hcy using fun s => (y s).2
    obtain ⟨x, hx⟩ := hπ.2 c
    refine ⟨⟨x, (hZ x).2 fun s => ?_⟩, funext fun s => Subtype.ext ?_⟩
    · rw [show π s x = c s from congrFun hx s]
      exact hc s
    change (B' s).mkQ (π s x) = _
    rw [show π s x = c s from congrFun hx s]
    exact hcy s
  have hk : LinearMap.ker g = LinearMap.ker f := by
    ext x
    simp only [LinearMap.mem_ker, funext_iff]
    simp only [g, f, Subtype.ext_iff, LinearMap.pi_apply, LinearMap.comp_apply, Pi.zero_apply,
      LinearMap.submoduleMap_coe_apply, ZeroMemClass.coe_zero,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hB x
  exact ⟨((g.quotKerEquivOfSurjective hg).symm.trans (Submodule.quotEquivOfEq _ _ hk)).trans
    (f.quotKerEquivOfSurjective hf)⟩

end Pi

namespace ColouredKR

open MvPolynomial Koszul

variable {k σ : Type} [CommRing k] {wt : σ → ℤ} {γ : ℤ} {c m : ℕ}
  {F : Fin (m + 1) → Factor k σ} {e : (F 0).Gen ≃ Finset (Fin c)}

/-- The Koszul differential of zero rows is zero. -/
theorem differential_zero_rows {R : Type*} [CommRing R] :
    differential (0 : Fin c → R) 0 = 0 := by
  simp [differential_eq, raising, lowering]

/-- An element lies in a piece where its coordinates lie in the moved pieces. -/
theorem mem_totalPiece_iff_coordAt {a b : Fin c → MvPolynomial σ k} (h : IsKoszulHead F a b e)
    (x : Total F) (ε : ZMod 2) (i j : ℤ) :
    x ∈ totalPiece F wt ε i j ↔ ∀ S : Finset (Fin c), coordAt e S x ∈
      totalPiece (fun l : Fin m => F l.succ) wt (ε + (S.card : ZMod 2)) i
        (j - (F 0).qDegree (e.symm S)) := by
  have key : ∀ (S : ℕ) (p : ZMod 2), (S : ZMod 2) + p = ε ↔ p = ε + (S : ZMod 2) := fun S p => by
    generalize (S : ZMod 2) = s
    revert s p ε
    decide
  refine ⟨fun hx S g => ?_, fun hx w => ?_⟩
  · obtain ⟨p₁, p₂, p₃⟩ := sum_join h g S
    have hw := hx (join e g S)
    rw [p₁, p₂, p₃, key, ← coordAt_apply] at hw
    rw [sub_sub]
    exact hw
  · obtain ⟨g, S, rfl⟩ : ∃ g S, w = join e g S :=
      ⟨_, _, ((joinEquiv e).apply_symm_apply w).symm⟩
    obtain ⟨p₁, p₂, p₃⟩ := sum_join h g S
    have hw := hx S g
    rw [sub_sub] at hw
    rw [p₁, p₂, p₃, key, ← coordAt_apply]
    exact hw

/-- The differential of the product, one part for each set of zero rows. -/
theorem coordAt_totalD_zeroRows (h : IsKoszulHead F 0 0 e) (S : Finset (Fin c)) (x : Total F) :
    coordAt e S (totalD F x) = (((-1 : kˣ) ^ S.card : kˣ) : k) •
      totalD (fun l : Fin m => F l.succ) (coordAt e S x) := by
  refine Finsupp.ext fun g => ?_
  rw [coordAt_apply, ← peel_apply, (peel_totalD h x S).1 g, differential_zero_rows,
    LinearMap.zero_apply, Finsupp.zero_apply, zero_add, Finsupp.smul_apply,
    MvPolynomial.smul_eq_C_mul]
  simp

/-- An element is given by its parts at the sets of rows. -/
theorem bijective_coordAt (e : (F 0).Gen ≃ Finset (Fin c)) :
    Function.Bijective fun x S => coordAt e S x := by
  classical
  refine ⟨fun x y hxy => (peel e).injective (Finsupp.ext fun g => Finsupp.ext fun S => ?_),
    fun f => ⟨(peel e).symm (Finsupp.onFinset (Finset.univ.biUnion fun S => (f S).support)
      (fun g => Finsupp.equivFunOnFinite.symm fun S => f S g) fun g hg => ?_), ?_⟩⟩
  · exact DFunLike.congr_fun (congrFun hxy S) g
  · obtain ⟨S, hS⟩ : ∃ S, f S g ≠ 0 := by
      by_contra hc
      simp only [ne_eq, not_exists, not_not] at hc
      exact hg (Finsupp.ext fun S => by simp [hc S])
    exact Finset.mem_biUnion.2 ⟨S, Finset.mem_univ _, Finsupp.mem_support_iff.2 hS⟩
  · funext S
    refine Finsupp.ext fun g => ?_
    rw [coordAt_apply, ← peel_apply, LinearEquiv.apply_symm_apply]
    simp

/-- **A factor of zero rows in front of a complex of potential zero** keeps it one, if the
differential of the factorizations is homogeneous. -/
theorem isTotalComplex_zeroHead (h : IsKoszulHead F 0 0 e)
    (hT : IsTotalComplex (fun l : Fin m => F l.succ) wt γ) : IsTotalComplex F wt γ := by
  have hd := coordAt_totalD_zeroRows h
  have hext : ∀ {x y : Total F}, (∀ S, coordAt e S x = coordAt e S y) → x = y :=
    fun h' => (bijective_coordAt e).1 (funext h')
  refine ⟨fun x => hext fun S => by simp [hd, hT.sq], fun x hx => hext fun S => ?_,
    fun ε i j x hx => (mem_totalPiece_iff_coordAt h _ _ _ _).2 fun S => ?_⟩
  · have hz : totalD (fun l : Fin m => F l.succ) (coordAt e S x) = 0 := by
      have := hd S x
      rw [hx, map_zero] at this
      simpa [smul_smul, ← Units.val_mul, ← mul_pow] using
        congrArg ((((-1 : kˣ) ^ S.card : kˣ) : k) • ·) this.symm
    rw [hd, (peel_totalD h x S).2, hT.cycle _ hz, smul_zero, map_zero]
  · rw [hd]
    refine Submodule.smul_mem _ _ ?_
    convert hT.piece _ _ _ _ ((mem_totalPiece_iff_coordAt h x ε i j).1 hx S) using 2 <;> ring

/-- **The homology with a factor of zero rows** in front: one shifted copy of that of the other
factors for each set of rows. -/
theorem totalHomology_zeroHead (h : IsKoszulHead F 0 0 e) (hT : IsTotalComplex F wt γ) :
    IsTotalComplex (fun l : Fin m => F l.succ) wt γ ∧
      ∀ ε i j, Nonempty (totalHomology F wt ε i j ≃ₗ[k] ∀ S : Finset (Fin c),
        totalHomology (fun l : Fin m => F l.succ) wt (ε + (S.card : ZMod 2)) i
          (j - (F 0).qDegree (e.symm S))) := by
  classical
  have hd := coordAt_totalD_zeroRows h
  have hδ : ∀ (S : Finset (Fin c)) x, coordAt e S (totalDelta F x) =
      totalDelta (fun l : Fin m => F l.succ) (coordAt e S x) := fun S x => (peel_totalD h x S).2
  have hbij := bijective_coordAt e
  let π : Finset (Fin c) → Total F →ₗ[k] Total fun l : Fin m => F l.succ :=
    fun S => (coordAt e S).restrictScalars k
  refine ⟨⟨fun y => ?_, fun y hy => ?_, fun ε i j y hy => ?_⟩, fun ε i j =>
    nonempty_cycleHomologyPiEquiv π hbij (fun S => (-1) ^ S.card) hd hδ
      (fun x => mem_totalPiece_iff_coordAt h x ε i j)
      fun x => mem_totalPiece_iff_coordAt h x ε (i - 1) j⟩
  · obtain ⟨x, hx⟩ := hbij.2 fun _ => y
    have := congrArg (coordAt e ∅) (hT.sq x)
    simpa [hd, show coordAt e ∅ x = y from congrFun hx ∅] using this
  · obtain ⟨x, hx⟩ := hbij.2 fun S => if S = ∅ then y else 0
    have hx' : ∀ S, coordAt e S x = if S = ∅ then y else 0 := congrFun hx
    have := congrArg (coordAt e ∅) (hT.cycle x (hbij.1 (funext fun S => by
      simp only [map_zero]
      rw [hd, hx']
      split <;> simp [hy])))
    simpa [hd, hδ, hx'] using this
  · obtain ⟨x, hx⟩ := hbij.2 fun S => if S = ∅ then y else 0
    have hx' : ∀ S, coordAt e S x = if S = ∅ then y else 0 := congrFun hx
    have hxp : x ∈ totalPiece F wt ε i (j + (F 0).qDegree (e.symm ∅)) :=
      (mem_totalPiece_iff_coordAt h x ε i _).2 fun S => by
        rw [hx']
        split
        · subst S
          simpa using hy
        · exact zero_mem _
    have := (mem_totalPiece_iff_coordAt h _ _ _ _).1 (hT.piece _ _ _ x hxp) ∅
    simp only [hd, hx', Finset.card_empty, pow_zero, Units.val_one, one_smul, if_true,
      Nat.cast_zero, add_zero] at this
    convert this using 2
    ring

variable {L : List (Factor k σ)} {G : Factor k σ}

/-- **A first factor of zero rows in a list.** -/
theorem totalHomology_zeroHead_cons {e : G.Gen ≃ Finset (Fin c)}
    (h : IsKoszulHead (listFamily (G :: L)) 0 0 e)
    (hT : IsTotalComplex (listFamily (G :: L)) wt γ) :
    IsTotalComplex (listFamily L) wt γ ∧
      ∀ ε i j, Nonempty (totalHomology (listFamily (G :: L)) wt ε i j ≃ₗ[k]
        ∀ S : Finset (Fin c), totalHomology (listFamily L) wt (ε + (S.card : ZMod 2)) i
          (j - G.qDegree (e.symm S))) :=
  totalHomology_zeroHead h hT

end ColouredKR

end FoamCat
