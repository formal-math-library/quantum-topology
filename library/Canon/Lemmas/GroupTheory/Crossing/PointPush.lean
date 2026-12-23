/-
The pushes of a point that keep the class of a loop.
-/
import Canon.Lemmas.GroupTheory.Crossing.Basic
import Canon.Lemmas.GroupTheory.Crossing.Detects

/-!
# Point pushes that keep a loop

A free group has a loop `r` round a point and a retraction `p` onto the loops of the surface with
the point filled in. A push along `w` is an automorphism that fixes `r` and is conjugation by `w`
after filling. If the pushes along the vertex group `A` keep the class of the loop `b` and the
push along `t` displaces it across `r` once, then only pushes along `A` keep that class. If the
filled surface is closed up by a further quotient `q`, then in a product of a push and a
conjugate of a push by a map exchanging the two points only the second push along `A` keeps it.

## Main definitions

* `CrossingMap.pushCrossings`: the crossings of a push.

## Main results

* `CrossingMap.Push.mem_of_isConj`: pushes which keep the class.
* `CrossingMap.Push.mem_of_isConj_conj`: conjugated pushes which keep the class.
-/

namespace CrossingMap

variable {F M : Type*} [Group F] [Group M]

/-- The pushes of the point round which `r` runs, with a crossed map counting it. -/
structure Push (p : F →* M) (s : M →* F) (r : F) (Θ : M →* MulAut F) (de : F → M →₀ ℤ)
    (b : M) : Prop where
  /-- The section. -/
  p_s : ∀ u, p (s u) = u
  /-- Filling forgets the loop. -/
  p_r : p r = 1
  /-- The loop and the others generate. -/
  gen : Subgroup.closure (insert r (Set.range s)) = ⊤
  /-- A push is inner after filling. -/
  covers : ∀ w, Covers p (Θ w) w
  /-- A push fixes the loop. -/
  fixes : ∀ w, Θ w r = r
  /-- The counting map is crossed. -/
  crossed : IsCrossed p de
  /-- It counts the loop once. -/
  de_r : de r = Finsupp.single 1 1
  /-- It counts none of the others. -/
  de_s : ∀ u, de (s u) = 0

/-- The crossings of a push with the loop `b`. -/
noncomputable def pushCrossings (p : F →* M) (s : M →* F) (Θ : M →* MulAut F)
    (de : F → M →₀ ℤ) (b : M) (w : M) : M ⧸ Subgroup.zpowers (p (s b)) →₀ ℤ :=
  disp p (s b) (Θ w) w de

namespace Push

variable {p : F →* M} {s : M →* F} {r : F} {Θ : M →* MulAut F} {de : F → M →₀ ℤ} {b : M}
  (P : Push p s r Θ de b)
include P

/-- The section is crossed-compatible: a crossed map restricts to the filled surface. -/
theorem crossed_comp_s {G : Type*} [Group G] {q : M →* G} {d : F → G →₀ ℤ}
    (hd : IsCrossed (q.comp p) d) : IsCrossed q (d ∘ s) := fun u v => by
  simp [hd (s u) (s v), P.p_s]

/-- A crossed map is its count of the loop plus one through filling. -/
theorem eq_add {d : F → M →₀ ℤ} (hd : IsCrossed p d) {h : M} (hr : d r = Finsupp.single h 1) :
    d = rmul h ∘ de + (d ∘ s) ∘ p := by
  have hid : IsCrossed ((MonoidHom.id M).comp p) d := hd
  have hc := (P.crossed_comp_s hid).comp p
  refine hd.eq_of_eqOn ((P.crossed.rmul h).add hc) P.gen ?_
  rintro x (rfl | ⟨u, rfl⟩)
  · simp [hr, P.p_r, P.de_r, hd.map_one, rmul]
  · simp [P.p_s, P.de_s, rmul]

/-- **Crossings of pushes add up.** -/
theorem pushCrossings_mul (w w' : M) :
    pushCrossings p s Θ de b (w * w') =
      pushCrossings p s Θ de b w + (pushCrossings p s Θ de b w').mapDomain (w • ·) := by
  have hd : IsCrossed p (pull (Θ w) w de) := P.crossed.pull (P.covers w)
  have hid : IsCrossed ((MonoidHom.id M).comp p) (pull (Θ w) w de) := hd
  have he := P.eq_add hd (h := w⁻¹) (by simp [pull, P.fixes, P.de_r, shift])
  have h0 := disp_comp_of_inner (b := s b) (p := p) (q := MonoidHom.id M)
    (P.crossed_comp_s hid) (θ := Θ w') (w := w') (P.covers w')
  rw [pushCrossings, map_mul, show Θ w * Θ w' = (Θ w').trans (Θ w) from rfl, disp_mul]
  congr 1
  rw [he, disp_add, disp_rmul, inv_inv]
  exact (congrArg (_ + ·) h0).trans (add_zero _)

/-- A push along which the class is kept has no crossings. -/
theorem pushCrossings_eq_zero {w : M} (h : IsConj (s b) (Θ w (s b))) :
    pushCrossings p s Θ de b w = 0 := by
  obtain ⟨c, hc⟩ := isConj_iff.1 h
  exact disp_eq_zero P.crossed (P.covers w) hc.symm (.inl (P.de_s b))

/-- A push displacing the class across the loop crosses once. -/
theorem pushCrossings_eq_single {t : M} (h : Θ t (s b) = r⁻¹ * s (t * b * t⁻¹)) :
    pushCrossings p s Θ de b t =
      Finsupp.single ((t : M) : M ⧸ Subgroup.zpowers (p (s b))) (-1) := by
  rw [pushCrossings, disp, pull, h, P.crossed, P.crossed.map_inv, P.de_r, P.de_s, P.de_s,
    map_inv, P.p_r, inv_one, shift_one]
  simp [shift, cosets, ← Finsupp.single_neg]

variable {A : Subgroup M} {t : M} (hgen : Subgroup.closure ((A : Set M) ∪ {t}) = ⊤)
  (hb : b ∈ A) (htb : t * b * t⁻¹ ∈ A) (hA : ∀ a ∈ A, IsConj (s b) (Θ a (s b)))
  (ht : Θ t (s b) = r⁻¹ * s (t * b * t⁻¹))

include hgen hb htb hA ht in
/-- **Pushes which keep the class run in the vertex group.** -/
theorem mem_of_isConj {w : M} (h : IsConj (s b) (Θ w (s b))) : w ∈ A := by
  refine mem_of_eq_zero (δ := pushCrossings p s Θ de b) (B := Subgroup.zpowers (p (s b)))
    P.pushCrossings_mul (fun a ha => P.pushCrossings_eq_zero (hA a ha))
    (P.pushCrossings_eq_single ht) hgen ?_ ?_ (P.pushCrossings_eq_zero h)
  all_goals
    intro x hx
    rw [P.p_s] at hx
    obtain ⟨k, rfl⟩ := hx
  · exact A.zpow_mem hb k
  · show t * b ^ k * t⁻¹ ∈ A
    rw [← conj_zpow]
    exact A.zpow_mem htb k

omit hgen hb htb hA ht in
/-- The crossed map counting the loop over a further quotient. -/
theorem exists_count {G : Type*} [Group G] (q : M →* G) :
    ∃ E : F → G →₀ ℤ, IsCrossed (q.comp p) E ∧ E r = Finsupp.single 1 1 ∧ (∀ u, E (s u) = 0) ∧
      ∀ w, disp (q.comp p) (s b) (Θ w) (q w) E =
        (pushCrossings p s Θ de b w).mapDomain (cosetMap q (p (s b))) :=
  ⟨fun x => (de x).mapDomain q, P.crossed.map q, by simp [P.de_r],
    fun u => by simp [P.de_s], fun w => disp_map q p (s b) (Θ w) w de⟩

include hgen hb htb hA ht in
/-- A push whose crossings vanish on the cosets of the preimage of the cyclic group of the loop
lies in the vertex group and the kernel of the quotient. -/
theorem mem_sup_of_cosets_eq_zero {G : Type*} [Group G] (q : M →* G)
    (hker : q.ker ≤ Subgroup.normalClosure ((A : Set M) ∩ q.ker))
    (hle : Subgroup.zpowers (p (s b)) ≤ (Subgroup.zpowers (q (p (s b)))).comap q) {w : M}
    (hv : (pushCrossings p s Θ de b w).mapDomain (Subgroup.quotientMapOfLE hle) = 0) :
    w ∈ A ⊔ q.ker := by
  set δ := pushCrossings p s Θ de b
  set B : Subgroup M := (Subgroup.zpowers (q (p (s b)))).comap q with hB
  let ι : M ⧸ Subgroup.zpowers (p (s b)) → M ⧸ B := Subgroup.quotientMapOfLE hle
  have hmul : ∀ x y, (δ (x * y)).mapDomain ι =
      (δ x).mapDomain ι + ((δ y).mapDomain ι).mapDomain (x • ·) := fun x y => by
    show (pushCrossings p s Θ de b (x * y)).mapDomain ι = _
    rw [P.pushCrossings_mul, Finsupp.mapDomain_add]
    congr 1
    refine Finsupp.mapDomain_comp.symm.trans (Eq.trans ?_ Finsupp.mapDomain_comp)
    refine Finsupp.mapDomain_congr fun z _ => ?_
    induction z using QuotientGroup.induction_on with | _ z => rfl
  -- the kernel acts trivially on the cosets, so the pushes along it displace nothing
  have htriv : ∀ k ∈ q.ker, ∀ u : M ⧸ B →₀ ℤ, u.mapDomain (k • ·) = u := fun k hk u => by
    refine (Finsupp.mapDomain_congr fun y _ => ?_).trans Finsupp.mapDomain_id
    induction y using QuotientGroup.induction_on with | _ y => ?_
    show ((k * y : M) : M ⧸ B) = (y : M ⧸ B)
    rw [QuotientGroup.eq, hB, Subgroup.mem_comap]
    simp [MonoidHom.mem_ker.1 hk]
  have hone : (δ 1).mapDomain ι = 0 :=
    map_one_eq_zero (δ := fun w => (δ w).mapDomain ι) hmul
  let K : Subgroup M :=
    { carrier := {x | (δ x).mapDomain ι = 0}
      one_mem' := hone
      mul_mem' := fun {x y} (hx : _ = _) (hy : _ = _) => by
        show _ = _
        rw [hmul, hx, hy, Finsupp.mapDomain_zero, add_zero]
      inv_mem' := fun {x} (hx : _ = _) => by
        show _ = _
        have e := hmul x x⁻¹
        rw [mul_inv_cancel, hone, hx, zero_add] at e
        refine Finsupp.mapDomain_injective (MulAction.injective x) ?_
        rw [Finsupp.mapDomain_zero]
        exact e.symm }
  have hAK : A ≤ K := fun x hx => by
    show _ = _
    simp only [δ, P.pushCrossings_eq_zero (hA x hx), Finsupp.mapDomain_zero]
  have hK : A ⊔ q.ker ≤ K := by
    refine sup_le hAK (hker.trans ?_)
    show Subgroup.closure _ ≤ K
    rw [Subgroup.closure_le]
    intro y hy
    obtain ⟨a, ⟨haA, hak⟩, hay⟩ := Group.mem_conjugatesOfSet_iff.1 hy
    obtain ⟨c, rfl⟩ := isConj_iff.1 hay
    show _ = _
    rw [hmul, hmul c a, show (δ a).mapDomain ι = 0 from hAK haA, Finsupp.mapDomain_zero, add_zero,
      show (fun z : M ⧸ B => (c * a) • z) = (c • ·) ∘ (a • ·) from funext fun z => mul_smul c a z,
      Finsupp.mapDomain_comp, htriv a hak, ← hmul, mul_inv_cancel, hone]
  have hgen' : Subgroup.closure (((A ⊔ q.ker : Subgroup M) : Set M) ∪ {t}) = ⊤ :=
    top_unique (hgen.ge.trans (Subgroup.closure_mono
      (Set.union_subset_union_left _ fun x hx => Subgroup.mem_sup_left hx)))
  have hA' : ∀ x ∈ A ⊔ q.ker, (δ x).mapDomain ι = 0 := fun x hx => hK hx
  refine mem_of_eq_zero (δ := fun w => (δ w).mapDomain ι) (B := B) (A := A ⊔ q.ker) hmul
    hA' ?_ hgen' (fun x hx => ?_) (fun x hx => ?_) hv
  · simp only [δ, P.pushCrossings_eq_single ht, Finsupp.mapDomain_single]
    rfl
  all_goals
    rw [hB, Subgroup.mem_comap] at hx
    obtain ⟨k, hk⟩ := hx
    rw [P.p_s] at hk
    have hx' : x * (b ^ k)⁻¹ ∈ q.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, map_zpow, ← hk, mul_inv_cancel]
  · simpa using mul_mem (Subgroup.mem_sup_right (S := A) hx')
      (Subgroup.mem_sup_left (T := q.ker) (A.zpow_mem hb k))
  · rw [show t * x * t⁻¹ = t * (x * (b ^ k)⁻¹) * t⁻¹ * (t * b * t⁻¹) ^ k by rw [conj_zpow]; group]
    exact mul_mem (Subgroup.mem_sup_right (q.normal_ker.conj_mem _ hx' t))
      (Subgroup.mem_sup_left (A.zpow_mem htb k))

include hgen hb htb hA ht in
/-- **Conjugated pushes which keep the class run in the vertex group** and the kernel of the
quotient. -/
theorem mem_of_isConj_conj {G : Type*} [Group G] (q : M →* G)
    (hker : q.ker ≤ Subgroup.normalClosure ((A : Set M) ∩ q.ker))
    (hcent : ∀ z, Commute z (q b) → z ∈ Subgroup.zpowers (q b))
    {φ : MulAut F} {ζ : G} (hφ : Covers (q.comp p) φ ζ) (hφb : IsConj (s b) (φ (s b)))
    {ξ : M → G →₀ ℤ} (hξ : IsCrossed q ξ) (hξb : ξ b = 0) {a a' : M}
    (hV : shift ζ⁻¹ (ξ (p (φ r))) + Finsupp.single (q a') 1 = Finsupp.single (q a) 1)
    (χ : M →* Multiplicative ℤ) (hχq : q.ker ≤ χ.ker) (hχb : χ b = 1) (hχa : χ a ≠ χ a')
    {w₁ w₂ : M} (h : IsConj (s b) ((Θ w₁ * (φ * Θ w₂ * φ⁻¹)) (s b))) : w₂ ∈ A ⊔ q.ker := by
  obtain ⟨E, hE, hEr, hEs, hdisp⟩ := P.exists_count q
  have hd : IsCrossed (q.comp p) (ξ ∘ p) := hξ.comp p
  have hbc : (q.comp p) (s b) = q b := congrArg q (P.p_s b)
  have cov : ∀ w, Covers (q.comp p) (Θ w) (q w) := fun w x => by simp [P.covers w x]
  have hz : q (p (φ r)) = 1 := by
    have := hφ r
    simp only [MonoidHom.comp_apply, P.p_r, map_one] at this
    simpa using this
  have hφ0 : ∀ d : F → G →₀ ℤ, IsCrossed (q.comp p) d → disp (q.comp p) (s b) φ ζ d = 0 := by
    obtain ⟨c, hc⟩ := isConj_iff.1 hφb
    exact fun d hd => disp_eq_zero hd hφ hc.symm (.inr (by rwa [hbc]))
  set d₁ := pull (Θ w₁) (q w₁) (ξ ∘ p) with hd₁
  set d₂ := pull φ ζ d₁ with hd₂
  have hd₁c : IsCrossed (q.comp p) d₁ := hd.pull (cov w₁)
  have hd₂c : IsCrossed (q.comp p) d₂ := hd₁c.pull hφ
  have key : disp (q.comp p) (s b) (Θ w₂) (q w₂) d₂ = 0 := by
    obtain ⟨c, hc⟩ := isConj_iff.1 h
    have hcov : Covers (q.comp p) (((φ.symm.trans (Θ w₂)).trans φ).trans (Θ w₁))
        (q w₁ * (ζ * (q w₂ * ζ⁻¹))) :=
      (cov w₁).trans (hφ.trans ((cov w₂).trans hφ.symm))
    have e := disp_eq_zero (b := s b) hd hcov hc.symm (.inl (by simp [P.p_s, hξb]))
    rw [disp_mul, disp_conj (hφ0 _ hd₁c) (hφ0 _ ((hd₂c.pull (cov w₂)).pull hφ.symm)),
      disp_comp_of_inner hξ (P.covers w₁), zero_add] at e
    exact e
  -- the carried back map counts the two translates
  have hr : d₂ r + Finsupp.single (q a') 1 = Finsupp.single (q a) 1 := by
    rw [← hV, hd₂, hd₁]
    simp only [pull, Function.comp_apply, P.covers w₁ (φ r), hξ.map_conj]
    congr 2
    rw [shift_add, shift_add, shift_neg, shift_shift, shift_shift, inv_mul_cancel, shift_one,
      map_mul, map_mul, map_inv, hz, mul_one, mul_inv_cancel, mul_one]
    abel
  have hsplit : d₂ + rmul (q a') ∘ E = rmul (q a) ∘ E + (d₂ ∘ s) ∘ p := by
    refine (hd₂c.add (hE.rmul _)).eq_of_eqOn ((hE.rmul _).add ((P.crossed_comp_s hd₂c).comp p))
      P.gen ?_
    rintro x (rfl | ⟨u, rfl⟩)
    · simp [hEr, P.p_r, hd₂c.map_one, rmul, hr]
    · simp [hEs, P.p_s, rmul]
  set δ := pushCrossings p s Θ de b
  set B : Subgroup M := (Subgroup.zpowers (q (p (s b)))).comap q with hB
  have hle : Subgroup.zpowers (p (s b)) ≤ B := by
    rw [Subgroup.zpowers_le, hB, Subgroup.mem_comap]
    exact Subgroup.mem_zpowers _
  let ι : M ⧸ Subgroup.zpowers (p (s b)) → M ⧸ B := Subgroup.quotientMapOfLE hle
  let j : M ⧸ B → G ⧸ Subgroup.zpowers (q (p (s b))) := Quotient.map' q fun x y hxy => by
    rw [QuotientGroup.leftRel_apply] at hxy ⊢
    simpa [hB] using hxy
  have hj : Function.Injective j := fun x y => by
    induction x using QuotientGroup.induction_on with | _ x => ?_
    induction y using QuotientGroup.induction_on with | _ y => ?_
    intro hxy
    have h' : ((q x : G) : G ⧸ Subgroup.zpowers (q (p (s b)))) = (q y : G) := hxy
    rw [QuotientGroup.eq] at h' ⊢
    simpa [hB] using h'
  set v := (δ w₂).mapDomain ι
  have hX : disp (q.comp p) (s b) (Θ w₂) (q w₂) E = v.mapDomain j := by
    show _ = ((δ w₂).mapDomain ι).mapDomain j
    rw [hdisp]
    refine Eq.trans ?_ Finsupp.mapDomain_comp
    refine Finsupp.mapDomain_congr fun y _ => ?_
    induction y using QuotientGroup.induction_on with | _ y => rfl
  have htwo : v.mapDomain (a'⁻¹ • ·) = v.mapDomain (a⁻¹ • ·) := by
    have e := congrArg (disp (q.comp p) (s b) (Θ w₂) (q w₂)) hsplit
    rw [disp_add, disp_add, disp_rmul, disp_rmul, key, zero_add,
      disp_comp_of_inner (P.crossed_comp_s hd₂c) (P.covers w₂), add_zero, hX] at e
    have hequiv : ∀ (c : M) (u : M ⧸ B →₀ ℤ), (u.mapDomain j).mapDomain ((q c)⁻¹ • ·) =
        (u.mapDomain (c⁻¹ • ·)).mapDomain j := fun c u => by
      rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
      congr 1
      funext y
      induction y using QuotientGroup.induction_on with | _ y => ?_
      show (((q c)⁻¹ * q y : G) : G ⧸ Subgroup.zpowers (q (p (s b)))) = (q (c⁻¹ * y) : G)
      rw [map_mul, map_inv]
    replace e := (hequiv a' v).symm.trans (e.trans (hequiv a v))
    exact Finsupp.mapDomain_injective hj e
  -- so they vanish
  have hv : v = 0 := by
    refine eq_zero_of_mapDomain_eq (MulAction.injective (a * a'⁻¹)) (fun n y hn hy => ?_) ?_
    · induction y using QuotientGroup.induction_on with | _ y => ?_
      rw [smul_iterate] at hy
      change (((a * a'⁻¹) ^ n * y : M) : M ⧸ B) = (y : M ⧸ B) at hy
      rw [QuotientGroup.eq, hB, Subgroup.mem_comap] at hy
      obtain ⟨k, hk⟩ := hy
      have hmem : ((a * a'⁻¹) ^ n * y)⁻¹ * y * (b ^ k)⁻¹ ∈ q.ker := by
        rw [P.p_s] at hk
        simp only at hk
        rw [MonoidHom.mem_ker, map_mul, map_inv, map_zpow, ← hk, mul_inv_cancel]
      have hc := MonoidHom.mem_ker.1 (hχq hmem)
      rw [map_mul, map_mul, map_inv, map_inv, map_mul, map_pow, map_zpow, hχb, one_zpow, inv_one,
        mul_one, mul_inv_rev, mul_comm (χ y)⁻¹, inv_mul_cancel_right, inv_eq_one, map_mul,
        map_inv] at hc
      have h2 := congrArg Multiplicative.toAdd hc
      simp [hn, ← sub_eq_add_neg, sub_eq_zero] at h2
      exact hχa (Multiplicative.toAdd.injective h2)
    · have e := congrArg (Finsupp.mapDomain (a • ·)) htwo
      simp [← Finsupp.mapDomain_comp, Function.comp_def, smul_smul] at e
      exact e.trans Finsupp.mapDomain_id
  exact P.mem_sup_of_cosets_eq_zero hgen hb htb hA ht q hker hle hv

end Push

end CrossingMap
