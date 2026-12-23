/-
Left orders on the groups of Seifert manifolds with three fillings.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.FilledInjective
import Canon.Lemmas.FurtherProofs.GraphManifold.LineOrder
import Canon.Lemmas.FurtherProofs.GraphManifold.OrbifoldKernel
import Canon.Lemmas.FurtherProofs.GraphManifold.OrderExtension
import Canon.Lemmas.FurtherProofs.GraphManifold.Realisation

/-!
# Left orders on the groups of filled pieces

Solid tori are glued to some of the boundary tori of a pair of pants times the circle.  If a
boundary torus is left, the group of the result is left-orderable.  If none is left, it is so when
the slopes of the three solid tori fit together and the homology is finite: then the group acts on
the line, the fibre as the translation by one, and the kernel of this action is left-orderable.

## Main results

* `GraphManifold.IsFilled.leftOrderable_of_map`: maps to left-orderable groups that keep the fibre.
* `GraphManifold.IsFilled.leftOrderable`: pieces with boundary.
* `GraphManifold.IsFilled.leftOrderable_of_isCoherent`: small Seifert manifolds.
-/

open Function Group

noncomputable section

namespace FurtherProofs.GraphManifold

/-- A group is left-orderable if it is mapped to a left-orderable group and the kernel of this map
is embedded in another one. -/
theorem leftOrderable_of_injective_ker {G H K : Type*} [Group G] [Group H] [Group K]
    (hH : LeftOrderable H) (hK : LeftOrderable K) (f : G →* H) {g : f.ker →* K} (hg : Injective g) :
    LeftOrderable G := by
  obtain ⟨lt, hlt, hmul⟩ := hH
  obtain ⟨lt', hlt', hmul'⟩ := hK
  refine ⟨fun x y => lt (f x) (f y) ∨ ∃ k : f.ker, x * k = y ∧ lt' 1 (g k),
    LeftInvariantOrder.isStrictTotalOrder_of _ ?_ ?_ ?_, ?_⟩
  · rintro x (h | ⟨k, h1, h2⟩)
    · exact irrefl _ h
    · obtain rfl : k = 1 := Subtype.ext (mul_eq_left.1 h1)
      rw [map_one] at h2
      exact irrefl _ h2
  · rintro x y z (h | ⟨k, rfl, hk⟩) (h' | ⟨k', rfl, hk'⟩)
    · exact .inl (_root_.trans h h')
    · exact .inl (by rwa [map_mul, MonoidHom.mem_ker.1 k'.2, mul_one])
    · exact .inl (by rwa [map_mul, MonoidHom.mem_ker.1 k.2, mul_one] at h')
    · exact .inr ⟨k * k', (mul_assoc _ _ _).symm, by
        rw [map_mul]
        exact LeftInvariantOrder.cone_mul hmul' hk hk'⟩
  · intro x y
    rcases trichotomous_of lt (f x) (f y) with h | h | h
    · exact .inl (.inl h)
    · obtain ⟨k, hk⟩ : ∃ k : f.ker, x * k = y :=
        ⟨⟨x⁻¹ * y, by rw [MonoidHom.mem_ker, map_mul, map_inv, h, inv_mul_cancel]⟩, by simp⟩
      rcases LeftInvariantOrder.cone_trichotomy hmul' (g k) with h | h | h
      · rw [map_eq_one_iff g hg] at h
        exact .inr (.inl (by rw [← hk, h.1, Subgroup.coe_one, mul_one]))
      · exact .inl (.inr ⟨k, hk, h.2.1⟩)
      · exact .inr (.inr (.inr ⟨k⁻¹, by simp [← hk], by rw [map_inv]; exact h.2.2⟩))
    · exact .inr (.inr (.inl h))
  · rintro x y z (h | ⟨k, rfl, hk⟩)
    · exact .inl (by simpa using hmul (f x) _ _ h)
    · exact .inr ⟨k, mul_assoc _ _ _, hk⟩

variable {V : Type*} [Group V] {F : Set (Fin 3)} {v : Fin 3 → Lattice} {p : PantsGroup →* V}

/-- Maps that kill the meridians descend to the filled piece. -/
theorem IsFilled.exists_map (h : IsFilled F v p) {H : Type*} [Group H] {φ : PantsGroup →* H}
    (hφ : ∀ j ∈ F, φ (peripheral j (v j)) = 1) : ∃ f : V →* H, ∀ x, f (p x) = φ x :=
  ⟨p.liftOfSurjective h.surjective ⟨φ, fun _ hx => h.map_eq_one hφ hx⟩,
    fun x => p.liftOfRightInverse_comp_apply _ _ _ x⟩

/-- The absolute value of an exponent does not matter in a subgroup. -/
theorem pow_natAbs_mem_iff {G : Type*} [Group G] {S : Subgroup G} {x : G} {a : ℤ} :
    x ^ a.natAbs ∈ S ↔ x ^ a ∈ S := by
  rcases Int.natAbs_eq a with h | h
  · conv_rhs => rw [h, zpow_natCast]
  · conv_rhs => rw [h, zpow_neg, zpow_natCast, inv_mem_iff]

/-- A filled piece is left-orderable if its group is mapped to a left-orderable group so that the
fibre becomes central and not trivial. -/
theorem IsFilled.leftOrderable_of_map (h : IsFilled F v p) (hv : ∀ j ∈ F, IsExceptional (v j))
    {Γ : Type*} [Group Γ] (hΓ : LeftOrderable Γ) (ρ : V →* Γ) {z : Γ}
    (hρz : ρ (p (1, .ofAdd 1)) = z) (hz : z ∈ Subgroup.center Γ) (hz1 : z ≠ 1)
    (hF : F = Set.univ → ¬ (Subgroup.center ρ.range).FiniteIndex) : LeftOrderable V := by
  have hcomm : ∀ x, Commute x z := fun x => (Subgroup.mem_center_iff.1 hz x)
  have : (Subgroup.zpowers z).Normal := ⟨by
    rintro _ ⟨n, rfl⟩ g
    exact ⟨n, by rw [((hcomm g).zpow_right n).eq, mul_inv_cancel_right]⟩⟩
  have hpow : ∀ n : ℤ, z ^ n = 1 → n = 0 := fun n hn => by
    obtain ⟨lt, hlt, hmul⟩ := hΓ
    by_contra h0
    exact hz1 (LeftInvariantOrder.eq_one_of_pow_eq_one hmul (Int.natAbs_ne_zero.2 h0)
      (pow_natAbs_eq_one.2 hn))
  let ψ : FreeGroup (Fin 2) →* Γ := (ρ.comp p).comp (MonoidHom.inl _ _)
  have hρ : ∀ w k, ρ (p (w, k)) = ψ w * z ^ k.toAdd := fun w k => by
    rw [← hρz, ← map_zpow, ← map_zpow]
    change _ = ρ (p (w, 1)) * _
    rw [← map_mul, ← map_mul]
    refine congrArg (fun x => ρ (p x)) (Prod.ext (by simp) ?_)
    simp [← ofAdd_zsmul]
  have hv1 : ∀ j ∈ F, p (peripheral j (v j)) = 1 := fun j hj => by
    rw [← MonoidHom.mem_ker, h.ker_eq]
    exact Subgroup.subset_normalClosure ⟨j, hj, rfl⟩
  have hψ' : ∀ j ∈ F, ψ (boundaryWord j) ^ (v j).toAdd 0 = z ^ (-(v j).toAdd 1) := fun j hj => by
    rw [zpow_neg, eq_inv_iff_mul_eq_one, ← map_zpow]
    exact (hρ _ (.ofAdd ((v j).toAdd 1))).symm.trans ((congrArg ρ (hv1 j hj)).trans (map_one ρ))
  -- the quotient by the fibre
  let n : Fin 3 → ℕ := fun j => ((v j).toAdd 0).natAbs
  let N := Subgroup.normalClosure {x | ∃ j ∈ F, x = boundaryWord j ^ n j}
  have hN : ∀ {S : Subgroup (FreeGroup (Fin 2))} [S.Normal],
      (∀ j ∈ F, boundaryWord j ^ (v j).toAdd 0 ∈ S) → N ≤ S := fun {S} _ hS =>
    Subgroup.normalClosure_le_normal fun _ ⟨j, hj, hx⟩ => hx ▸ pow_natAbs_mem_iff.2 (hS j hj)
  obtain ⟨δ, hδ⟩ := h.exists_map (φ := (QuotientGroup.mk' N).comp (MonoidHom.fst _ _)) fun j hj =>
    (QuotientGroup.eq_one_iff _).2 (pow_natAbs_mem_iff.1
      (Subgroup.subset_normalClosure ⟨j, hj, rfl⟩))
  let π : FreeGroup (Fin 2) ⧸ N →* Γ ⧸ Subgroup.zpowers z :=
    QuotientGroup.map N _ ψ (hN fun j hj => by
      rw [Subgroup.mem_comap, map_zpow, hψ' j hj]
      exact ⟨_, rfl⟩)
  have hδρ : ∀ x, π (δ x) = ρ x := fun x => by
    obtain ⟨⟨w, k⟩, rfl⟩ := h.surjective x
    rw [hρ, hδ]
    exact QuotientGroup.eq.2 ⟨k.toAdd, (inv_mul_cancel_left (ψ w) (z ^ k.toAdd)).symm⟩
  have hπ : LeftOrderable π.ker := leftOrderable_ker (QuotientGroup.mk' N)
    (QuotientGroup.mk'_surjective N) (QuotientGroup.ker_mk' N) π (fun j hj => ?_) fun hF' => ?_
  · let g : ρ.ker →* π.ker := (δ.comp ρ.ker.subtype).codRestrict π.ker fun x => by
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, hδρ]
      exact congrArg _ x.2
    refine leftOrderable_of_injective_ker hΓ hπ ρ (g := g)
      ((injective_iff_map_eq_one g).2 fun ⟨x, hρx⟩ hx => ?_)
    -- an element of the kernel that becomes trivial without the fibre is trivial
    obtain ⟨⟨w, k⟩, rfl⟩ := h.surjective x
    let K := (Subgroup.prod (⊥ : Subgroup (FreeGroup (Fin 2)))
      (⊤ : Subgroup (Multiplicative ℤ))).map p
    have hK : K.Normal := Subgroup.Normal.map inferInstance p h.surjective
    have hw : w ∈ N := (QuotientGroup.eq_one_iff w).1 ((hδ (w, k)).symm.trans
      (congrArg Subtype.val hx))
    obtain ⟨⟨w', l⟩, ⟨hw', -⟩, hl⟩ := hN (S := K.comap (p.comp (MonoidHom.inl _ _)))
      (fun j hj => by
        refine ⟨(1, .ofAdd (-(v j).toAdd 1)), ⟨rfl, trivial⟩, ?_⟩
        rw [← one_mul (p _), ← hv1 j hj, ← map_mul]
        exact congrArg p (Prod.ext (mul_one _) (add_neg_cancel ((v j).toAdd 1)))) hw
    obtain rfl : w' = 1 := hw'
    have h1 : p (w, k) = p (1, l * k) := by
      have h2 := congrArg (· * p (1, k)) hl
      simp only [MonoidHom.comp_apply, MonoidHom.inl_apply, ← map_mul] at h2
      simpa using h2.symm
    have h2 : ρ (p (1, l * k)) = 1 := h1 ▸ hρx
    rw [hρ, map_one, one_mul] at h2
    have h3 : l * k = 1 := hpow _ h2
    exact Subtype.ext (h1.trans (by rw [h3]; exact map_one p))
  · obtain ⟨hcop, h2⟩ := hv j hj
    have hy : ψ (boundaryWord j) ^ (v j).toAdd 0 ∈ Subgroup.zpowers z := ⟨_, (hψ' j hj).symm⟩
    refine ⟨Int.natAbs_pos.2 (abs_pos.1 (two_pos.trans_le h2)),
      Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one ?_) ?_⟩
    · exact (QuotientGroup.eq_one_iff _).2 (pow_natAbs_mem_iff.2 hy)
    · obtain ⟨k, hk⟩ : ∃ k, k = orderOf (π (QuotientGroup.mk' N (boundaryWord j))) := ⟨_, rfl⟩
      have h3 : π (QuotientGroup.mk' N (boundaryWord j)) ^ k = 1 := hk ▸ pow_orderOf_eq_one _
      obtain ⟨l, hl⟩ := (QuotientGroup.eq_one_iff (ψ (boundaryWord j) ^ k)).1 h3
      rw [← hk]
      have h4 : l * (v j).toAdd 0 + (v j).toAdd 1 * k = 0 := hpow _ (by
        rw [zpow_add, zpow_mul, show z ^ l = _ from hl, ← zpow_natCast, ← zpow_mul,
          mul_comm (k : ℤ), zpow_mul, hψ' j hj, ← zpow_mul, ← zpow_add, neg_mul, neg_add_cancel,
          zpow_zero])
      have h5 : (v j).toAdd 0 ∣ (v j).toAdd 1 * k := ⟨-l, by linarith⟩
      exact Int.natAbs_dvd_natAbs.2 (hcop.dvd_of_dvd_mul_left h5)
  · by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    let r := (QuotientGroup.mk' (Subgroup.zpowers z)).comp ρ.range.subtype
    have : Finite r.range := by
      refine Set.Finite.subset (Set.toFinite (π.range : Set (Γ ⧸ Subgroup.zpowers z))) ?_
      rintro _ ⟨⟨_, x, rfl⟩, rfl⟩
      exact ⟨δ x, hδρ x⟩
    refine hF hF' (Subgroup.finiteIndex_of_le (H := r.ker) fun x hx => ?_)
    obtain ⟨l, hl⟩ := (QuotientGroup.eq_one_iff x.1).1 hx
    refine Subgroup.mem_center_iff.2 fun y => Subtype.ext ?_
    change y.1 * x.1 = x.1 * y.1
    rw [← hl]
    exact (hcomm y).zpow_right l

/-- If the slopes of the filled tori belong to a triple with sum zero, the fibre has infinite order
in the homology. -/
theorem IsFilled.exists_map_real (h : IsFilled F v p) {t : Fin 3 → ℝ} (ht : ∑ j, t j = 0)
    (htv : ∀ j ∈ F, (v j).toAdd 0 * t j + (v j).toAdd 1 = 0) :
    ∃ f : V →* Multiplicative ℝ, f (p (1, .ofAdd 1)) = .ofAdd 1 := by
  obtain ⟨ψ, hψ⟩ := exists_map_boundaryWord (x := fun j => Multiplicative.ofAdd (t j)) 0 (by
    rw [Fin.sum_univ_three, add_assoc] at ht
    exact ht)
  obtain ⟨f, hf⟩ := h.exists_map (φ := ψ.coprod (AddMonoidHom.toMultiplicative (Int.castAddHom ℝ)))
    fun j hj => by
      change ψ (boundaryWord j ^ (v j).toAdd 0) * .ofAdd (((v j).toAdd 1 : ℤ) : ℝ) = _
      rw [map_zpow, hψ, ← ofAdd_zsmul, ← ofAdd_add, zsmul_eq_mul, htv j hj, ofAdd_zero]
  exact ⟨f, by simp [hf]⟩

/-- A filled pair of pants times the circle with boundary has a left-orderable group. -/
theorem IsFilled.leftOrderable (h : IsFilled F v p) (hv : ∀ j ∈ F, IsExceptional (v j))
    (hF : F ≠ Set.univ) : LeftOrderable V := by
  obtain ⟨i, hi⟩ := (Set.ne_univ_iff_exists_notMem F).1 hF
  let q : Fin 3 → ℝ := fun j => -(v j).toAdd 1 / (v j).toAdd 0
  obtain ⟨f, hf⟩ := h.exists_map_real (t := update q i (-∑ j ∈ Finset.univ \ {i}, q j)) (by
    rw [Finset.sum_update_of_mem (Finset.mem_univ i), neg_add_cancel]) fun j hj => by
      have h0 : ((v j).toAdd 0 : ℝ) ≠ 0 :=
        Int.cast_ne_zero.2 (abs_pos.1 (two_pos.trans_le (hv j hj).2))
      have hji : j ≠ i := fun e => hi (e ▸ hj)
      rw [update_of_ne hji, mul_div_cancel₀ _ h0, neg_add_cancel]
  exact h.leftOrderable_of_map hv ⟨(· < ·), inferInstance, fun f _ _ h => mul_lt_mul_right h f⟩ f hf
    (Subgroup.mem_center_iff.2 fun _ => mul_comm _ _) (by simp) fun h => (hF h).elim

/-- **Small Seifert manifolds.**  If the slopes of the three filled tori fit together and the
homology is finite, the group is left-orderable. -/
theorem IsFilled.leftOrderable_of_isCoherent (h : IsFilled Set.univ v p)
    (hv : ∀ j, IsExceptional (v j)) {s : Fin 3 → OnePoint ℝ} (hs : IsCoherent Set.univ s)
    (hsv : ∀ j, IsOnLine (v j) (s j)) [Finite (Abelianization V)] :
    Nontrivial V ∧ LeftOrderable V := by
  choose t hst ht using hsv
  obtain rfl := funext hst
  obtain ⟨f, hf, hτ, hconj⟩ := hs.exists_mul_mul_eq_one
  obtain ⟨T, hT⟩ : ∃ T : CircleDeg1Liftˣ, T = CircleDeg1Lift.translate (.ofAdd 1) := ⟨_, rfl⟩
  have hcomm : ∀ g, Commute g T := fun g => hT ▸
    Units.ext (CircleDeg1Lift.ext fun x => (g : CircleDeg1Lift).map_one_add x)
  have hTn : ∀ n : ℤ, T ^ n = CircleDeg1Lift.translate (.ofAdd (n : ℝ)) := fun n => by
    rw [hT, ← map_zpow, ← ofAdd_zsmul, zsmul_one]
  obtain ⟨ψ, hψ⟩ := exists_map_boundaryWord (x := f) 0 ((mul_assoc _ _ _).symm.trans hf)
  obtain ⟨ρ, hρ⟩ := h.exists_map (φ := ψ.noncommCoprod (zpowersHom _ T)
    fun w n => (hcomm (ψ w)).zpow_right n.toAdd) fun j _ => by
      change ψ (boundaryWord j ^ (v j).toAdd 0) * T ^ (v j).toAdd 1 = 1
      obtain ⟨g, hg⟩ := hconj j trivial
      have h1 : ((v j).toAdd 0 • t j : ℝ) = ((-(v j).toAdd 1 : ℤ) : ℝ) := by
        rw [zsmul_eq_mul, Int.cast_neg]
        linarith [ht j]
      rw [map_zpow, hψ, hg, conj_zpow, ← map_zpow, ← ofAdd_zsmul, h1, ← hTn,
        ((hcomm g).zpow_right _).eq, mul_inv_cancel_right, zpow_neg, inv_mul_cancel]
  have h1 : ρ (p (1, .ofAdd 1)) = T := by
    rw [hρ]
    change ψ 1 * T ^ (1 : ℤ) = T
    rw [map_one, one_mul, zpow_one]
  have hne : T ≠ 1 := fun h => by
    have h2 := congrArg (fun f : CircleDeg1Liftˣ => f 0) (hT.symm.trans h)
    simp at h2
  refine ⟨⟨p (1, .ofAdd 1), 1, fun h2 => hne (by rw [← h1, h2, map_one])⟩,
    h.leftOrderable_of_map (fun j _ => hv j) leftOrderable_circleDeg1Lift ρ h1
      (Subgroup.mem_center_iff.2 hcomm) hne fun _ hfin => ?_⟩
  -- if the quotient by the centre were finite, translation numbers would be additive
  have hfρ : ∀ j, ρ (p (boundaryWord j, 1)) = f j := fun j => by
    rw [hρ]
    change ψ (boundaryWord j) * T ^ (0 : ℤ) = f j
    rw [hψ, zpow_zero, mul_one]
  let c : Fin 3 → ρ.range := fun j => ⟨f j, _, hfρ j⟩
  have hc : c 0 * c 1 * c 2 = 1 := Subtype.ext hf
  have hcn : ∀ i j, Commute (f i ^ (Subgroup.center ρ.range).index : CircleDeg1Liftˣ) (f j) :=
    fun i j => (congrArg Subtype.val (Subgroup.mem_center_iff.1
      (MonoidHom.transferCenterPow ρ.range (c i)).2 (c j))).symm
  have h2 : f 0 ^ (Subgroup.center ρ.range).index * f 1 ^ (Subgroup.center ρ.range).index *
      f 2 ^ (Subgroup.center ρ.range).index = 1 := by
    have := congrArg (MonoidHom.transferCenterPow ρ.range) hc
    rw [map_mul, map_mul, map_one] at this
    exact congrArg (fun x : Subgroup.center ρ.range => (x.1 : CircleDeg1Liftˣ)) this
  have h3 : ∑ j, t j = 0 := by
    have h4 := congrArg (fun f : CircleDeg1Liftˣ => CircleDeg1Lift.translationNumber f) h2
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_one] at h4
    rw [CircleDeg1Lift.translationNumber_mul_of_commute,
      CircleDeg1Lift.translationNumber_mul_of_commute] at h4
    · simp only [CircleDeg1Lift.translationNumber_pow, hτ, CircleDeg1Lift.translationNumber_one,
        ← mul_add] at h4
      rw [Fin.sum_univ_three]
      exact (mul_eq_zero.1 h4).resolve_left (Nat.cast_ne_zero.2 Subgroup.FiniteIndex.index_ne_zero)
    · exact congrArg Units.val ((hcn 0 1).pow_right _).eq
    · exact congrArg Units.val (((hcn 0 2).mul_left (hcn 1 2)).pow_right _).eq
  obtain ⟨g, hg⟩ := h.exists_map_real h3 fun j _ => ht j
  have h4 := (Abelianization.lift g).isOfFinOrder
    (isOfFinOrder_of_finite (Abelianization.of (p (1, .ofAdd 1))))
  rw [Abelianization.lift_apply_of, hg] at h4
  obtain ⟨n, hn, h5⟩ := isOfFinOrder_iff_pow_eq_one.1 h4
  rw [← ofAdd_nsmul, nsmul_one, ofAdd_eq_one] at h5
  exact hn.ne' (Nat.cast_eq_zero.1 h5)

end FurtherProofs.GraphManifold
