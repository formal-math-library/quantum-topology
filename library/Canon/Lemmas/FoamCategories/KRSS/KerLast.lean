import Canon.Lemmas.Soergel.PartialTraceModel

/-!
# The invariants of the last variable as a functor

The invariants of the last variable of a complex of graded bimodules respect homotopy
equivalences, shifts and twisted direct sums, and commute with the complexes of the crossings of
the old strands.

## Main results

* `FoamCat.htpyEquiv_kerLast`: functoriality.
* `FoamCat.htpyEquiv_kerLast_shift`, `FoamCat.htpyEquiv_kerLast_twist`: shifts and twisted sums.
* `FoamCat.htpyEquiv_kerLast_positiveEH_tensor` and its negative twin: the old crossings.
-/

noncomputable section

namespace FoamCat

open Soergel Soergel.BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

section Functor

variable {M N : BimoduleComplex k (n + 1)}

/-- The restriction of a bimodule map to the invariants of the last variable. -/
def kerLastMap {a b : ℤ} {f : M.carrier →ₗ[k] N.carrier} (hf : IsBimodHom M N a b f) :
    M.kerLast.carrier →ₗ[k] N.kerLast.carrier :=
  LinearMap.codRestrict N.lastKer (f ∘ₗ M.kerLastIncl) fun x => N.mem_lastKer.mpr (by
    change N.theta (Fin.last n) (f (M.kerLastIncl x)) = 0
    rw [hf.theta_apply, show M.theta (Fin.last n) (M.kerLastIncl x) = 0 from M.mem_lastKer.mp x.2,
      map_zero])

/-- The restriction of a bimodule map is a bimodule map of the same bidegree. -/
theorem isBimodHom_kerLastMap {a b : ℤ} {f : M.carrier →ₗ[k] N.carrier}
    (hf : IsBimodHom M N a b f) : IsBimodHom M.kerLast N.kerLast a b (kerLastMap hf) where
  xl i _ := N.kerLastIncl_injective (hf.xl i.castSucc _)
  xr i _ := N.kerLastIncl_injective (hf.xr i.castSucc _)
  mem p q _ hx := hf.mem p q _ hx

/-- A homotopy equivalence restricts to the invariants of the last variable. -/
theorem htpyEquiv_kerLast (h : HtpyEquiv M N) : HtpyEquiv M.kerLast N.kerLast := by
  obtain ⟨e⟩ := h
  exact ⟨{ f := kerLastMap e.hf
           g := kerLastMap e.hg
           h := kerLastMap e.hh
           h' := kerLastMap e.hh'
           hf := isBimodHom_kerLastMap e.hf
           hg := isBimodHom_kerLastMap e.hg
           hh := isBimodHom_kerLastMap e.hh
           hh' := isBimodHom_kerLastMap e.hh'
           f_d := fun m => N.kerLastIncl_injective (e.f_d (M.kerLastIncl m))
           g_d := fun m => M.kerLastIncl_injective (e.g_d (N.kerLastIncl m))
           gf := fun m => M.kerLastIncl_injective (e.gf (M.kerLastIncl m))
           fg := fun m => N.kerLastIncl_injective (e.fg (N.kerLastIncl m)) }⟩

end Functor

/-- The invariants of a shift are the shift of the invariants. -/
theorem htpyEquiv_kerLast_shift (M : BimoduleComplex k (n + 1)) (a b : ℤ) :
    HtpyEquiv (M.shift a b).kerLast (M.kerLast.shift a b) :=
  ⟨HtpyData.ofEquiv' (LinearEquiv.refl k M.lastKer)
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun p q m hm => by rw [add_zero, add_zero]; exact hm⟩
    fun _ => rfl⟩

section Twist

variable {A B : BimoduleComplex k (n + 1)} (φ : TwistMap A B)

/-- The restriction of a twisting map to the invariants. -/
def twistMapKerLast : TwistMap A.kerLast B.kerLast where
  toFun := kerLastMap φ.isBimodHom
  isBimodHom := isBimodHom_kerLastMap φ.isBimodHom
  anti m := B.kerLastIncl_injective (φ.anti (A.kerLastIncl m))

theorem mem_lastKer_twist_iff (u : (twist A B φ).carrier) :
    u ∈ (twist A B φ).lastKer ↔ twist.fst u ∈ A.lastKer ∧ twist.snd u ∈ B.lastKer := by
  simp only [mem_lastKer]
  exact ⟨fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩, fun h => Prod.ext h.1 h.2⟩

/-- The invariants of a twisted direct sum are the twisted direct sum of the invariants. -/
def kerLastTwistEquiv :
    (twist A B φ).kerLast.carrier ≃ₗ[k] (twist A.kerLast B.kerLast (twistMapKerLast φ)).carrier :=
  LinearEquiv.ofLinearMap
    (LinearMap.prod
      (LinearMap.codRestrict A.lastKer (twist.fst ∘ₗ (twist A B φ).kerLastIncl)
        fun u => ((mem_lastKer_twist_iff φ _).mp u.2).1)
      (LinearMap.codRestrict B.lastKer (twist.snd ∘ₗ (twist A B φ).kerLastIncl)
        fun u => ((mem_lastKer_twist_iff φ _).mp u.2).2))
    (LinearMap.codRestrict (twist A B φ).lastKer
      (twist.inl ∘ₗ A.kerLastIncl ∘ₗ twist.fst + twist.inr ∘ₗ B.kerLastIncl ∘ₗ twist.snd)
      fun v => (mem_lastKer_twist_iff φ _).mpr ⟨by
        simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add, twist.fst_inl,
          twist.fst_inr, add_zero]
        exact (twist.fst v).2, by
        simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add, twist.snd_inl,
          twist.snd_inr, zero_add]
        exact (twist.snd v).2⟩)
    (LinearMap.ext fun v => Prod.ext (Subtype.ext (add_zero _)) (Subtype.ext (zero_add _)))
    (LinearMap.ext fun u => Subtype.ext (Prod.ext (add_zero _) (zero_add _)))

theorem htpyEquiv_kerLast_twist :
    HtpyEquiv (twist A B φ).kerLast (twist A.kerLast B.kerLast (twistMapKerLast φ)) :=
  ⟨HtpyData.ofEquiv' (kerLastTwistEquiv φ)
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun p q m hm => by rw [add_zero, add_zero]; exact hm⟩
    fun _ => rfl⟩

end Twist

section Crossing

variable (i j : Fin n) (X : BimoduleComplex k (n + 1))

theorem p0_theta_Fp (u : (Fp i.castSucc j.castSucc X).carrier) :
    Fp.p0 _ _ ((Fp i.castSucc j.castSucc X).theta (Fin.last n) u) =
      X.theta (Fin.last n) (Fp.p0 _ _ u) := by
  rw [BimoduleComplex.theta_apply, BimoduleComplex.theta_apply, map_sub, Fp.p0_xr,
    Fp.p0_xl_of_ne (Fin.castSucc_ne_last i).symm (Fin.castSucc_ne_last j).symm]

theorem p1_theta_Fp (u : (Fp i.castSucc j.castSucc X).carrier) :
    Fp.p1 _ _ ((Fp i.castSucc j.castSucc X).theta (Fin.last n) u) =
      X.theta (Fin.last n) (Fp.p1 _ _ u) := by
  rw [BimoduleComplex.theta_apply, BimoduleComplex.theta_apply, map_sub, Fp.p1_xr,
    Fp.p1_xl_of_ne (Fin.castSucc_ne_last i).symm (Fin.castSucc_ne_last j).symm]

theorem p2_theta_Fp (u : (Fp i.castSucc j.castSucc X).carrier) :
    Fp.p2 _ _ ((Fp i.castSucc j.castSucc X).theta (Fin.last n) u) =
      X.theta (Fin.last n) (Fp.p2 _ _ u) := by
  rw [BimoduleComplex.theta_apply, BimoduleComplex.theta_apply, map_sub, Fp.p2_xr, Fp.p2_xl]

theorem mem_lastKer_Fp_iff (u : (Fp i.castSucc j.castSucc X).carrier) :
    u ∈ (Fp i.castSucc j.castSucc X).lastKer ↔
      Fp.p0 _ _ u ∈ X.lastKer ∧ Fp.p1 _ _ u ∈ X.lastKer ∧ Fp.p2 _ _ u ∈ X.lastKer := by
  simp only [mem_lastKer]
  refine ⟨fun h => ⟨?_, ?_, ?_⟩, fun h => Fp.ext ?_ ?_ ?_⟩
  · rw [← p0_theta_Fp, h, map_zero]
  · rw [← p1_theta_Fp, h, map_zero]
  · rw [← p2_theta_Fp, h, map_zero]
  · rw [p0_theta_Fp, h.1, map_zero]
  · rw [p1_theta_Fp, h.2.1, map_zero]
  · rw [p2_theta_Fp, h.2.2, map_zero]

theorem eps_castSucc (p : Fin n) :
    eps k i.castSucc j.castSucc p.castSucc = eps k i j p := by
  simp [eps]

/-- The invariants of the model of a positive crossing of old strands are that model of the
invariants. -/
def kerLastFpEquiv :
    (Fp i.castSucc j.castSucc X).kerLast.carrier ≃ₗ[k] (Fp i j X.kerLast).carrier :=
  LinearEquiv.ofLinearMap
    (Fp.lift i j
      (LinearMap.codRestrict X.lastKer
        (Fp.p0 _ _ ∘ₗ (Fp i.castSucc j.castSucc X).kerLastIncl)
        fun u => ((mem_lastKer_Fp_iff i j X _).mp u.2).1)
      (LinearMap.codRestrict X.lastKer
        (Fp.p1 _ _ ∘ₗ (Fp i.castSucc j.castSucc X).kerLastIncl)
        fun u => ((mem_lastKer_Fp_iff i j X _).mp u.2).2.1)
      (LinearMap.codRestrict X.lastKer
        (Fp.p2 _ _ ∘ₗ (Fp i.castSucc j.castSucc X).kerLastIncl)
        fun u => ((mem_lastKer_Fp_iff i j X _).mp u.2).2.2))
    (LinearMap.codRestrict (Fp i.castSucc j.castSucc X).lastKer
      (Fp.lift i.castSucc j.castSucc (X.kerLastIncl ∘ₗ Fp.p0 i j) (X.kerLastIncl ∘ₗ Fp.p1 i j)
        (X.kerLastIncl ∘ₗ Fp.p2 i j))
      fun v => (mem_lastKer_Fp_iff i j X _).mpr
        ⟨(Fp.p0 i j v).2, (Fp.p1 i j v).2, (Fp.p2 i j v).2⟩)
    (LinearMap.ext fun _ => rfl) (LinearMap.ext fun _ => rfl)

theorem htpyEquiv_kerLast_Fp :
    HtpyEquiv (Fp i.castSucc j.castSucc X).kerLast (Fp i j X.kerLast) := by
  refine ⟨HtpyData.ofEquiv' (kerLastFpEquiv i j X) ⟨fun p u => ?_, fun _ _ => rfl,
    fun p q m hm => by rw [add_zero, add_zero]; exact hm⟩ fun _ => rfl⟩
  refine Fp.ext (Subtype.ext ?_) (Subtype.ext ?_) rfl
  · change Fp.p0 _ _ ((Fp i.castSucc j.castSucc X).xl p.castSucc u.1) = _
    rw [Fp.p0_xl, eps_castSucc]
    rfl
  · change Fp.p1 _ _ ((Fp i.castSucc j.castSucc X).xl p.castSucc u.1) = _
    rw [Fp.p1_xl, eps_castSucc]
    rfl

theorem p0_theta_Fm (u : (Fm i.castSucc j.castSucc X).carrier) :
    Fm.p0 _ _ ((Fm i.castSucc j.castSucc X).theta (Fin.last n) u) =
      X.theta (Fin.last n) (Fm.p0 _ _ u) := by
  rw [BimoduleComplex.theta_apply, BimoduleComplex.theta_apply, map_sub, Fm.p0_xr,
    Fm.p0_xl]

theorem p1_theta_Fm (u : (Fm i.castSucc j.castSucc X).carrier) :
    Fm.p1 _ _ ((Fm i.castSucc j.castSucc X).theta (Fin.last n) u) =
      X.theta (Fin.last n) (Fm.p1 _ _ u) := by
  rw [BimoduleComplex.theta_apply, BimoduleComplex.theta_apply, map_sub, Fm.p1_xr,
    Fm.p1_xl_of_ne (Fin.castSucc_ne_last i).symm (Fin.castSucc_ne_last j).symm]

theorem p2_theta_Fm (u : (Fm i.castSucc j.castSucc X).carrier) :
    Fm.p2 _ _ ((Fm i.castSucc j.castSucc X).theta (Fin.last n) u) =
      X.theta (Fin.last n) (Fm.p2 _ _ u) := by
  rw [BimoduleComplex.theta_apply, BimoduleComplex.theta_apply, map_sub, Fm.p2_xr,
    Fm.p2_xl_of_ne (Fin.castSucc_ne_last i).symm (Fin.castSucc_ne_last j).symm]

theorem mem_lastKer_Fm_iff (u : (Fm i.castSucc j.castSucc X).carrier) :
    u ∈ (Fm i.castSucc j.castSucc X).lastKer ↔
      Fm.p0 _ _ u ∈ X.lastKer ∧ Fm.p1 _ _ u ∈ X.lastKer ∧ Fm.p2 _ _ u ∈ X.lastKer := by
  simp only [mem_lastKer]
  refine ⟨fun h => ⟨?_, ?_, ?_⟩, fun h => Fm.ext ?_ ?_ ?_⟩
  · rw [← p0_theta_Fm, h, map_zero]
  · rw [← p1_theta_Fm, h, map_zero]
  · rw [← p2_theta_Fm, h, map_zero]
  · rw [p0_theta_Fm, h.1, map_zero]
  · rw [p1_theta_Fm, h.2.1, map_zero]
  · rw [p2_theta_Fm, h.2.2, map_zero]

/-- The invariants of the model of a negative crossing of old strands are that model of the
invariants. -/
def kerLastFmEquiv :
    (Fm i.castSucc j.castSucc X).kerLast.carrier ≃ₗ[k] (Fm i j X.kerLast).carrier :=
  LinearEquiv.ofLinearMap
    (Fm.lift i j
      (LinearMap.codRestrict X.lastKer
        (Fm.p0 _ _ ∘ₗ (Fm i.castSucc j.castSucc X).kerLastIncl)
        fun u => ((mem_lastKer_Fm_iff i j X _).mp u.2).1)
      (LinearMap.codRestrict X.lastKer
        (Fm.p1 _ _ ∘ₗ (Fm i.castSucc j.castSucc X).kerLastIncl)
        fun u => ((mem_lastKer_Fm_iff i j X _).mp u.2).2.1)
      (LinearMap.codRestrict X.lastKer
        (Fm.p2 _ _ ∘ₗ (Fm i.castSucc j.castSucc X).kerLastIncl)
        fun u => ((mem_lastKer_Fm_iff i j X _).mp u.2).2.2))
    (LinearMap.codRestrict (Fm i.castSucc j.castSucc X).lastKer
      (Fm.lift i.castSucc j.castSucc (X.kerLastIncl ∘ₗ Fm.p0 i j) (X.kerLastIncl ∘ₗ Fm.p1 i j)
        (X.kerLastIncl ∘ₗ Fm.p2 i j))
      fun v => (mem_lastKer_Fm_iff i j X _).mpr
        ⟨(Fm.p0 i j v).2, (Fm.p1 i j v).2, (Fm.p2 i j v).2⟩)
    (LinearMap.ext fun _ => rfl) (LinearMap.ext fun _ => rfl)

theorem htpyEquiv_kerLast_Fm :
    HtpyEquiv (Fm i.castSucc j.castSucc X).kerLast (Fm i j X.kerLast) := by
  refine ⟨HtpyData.ofEquiv' (kerLastFmEquiv i j X) ⟨fun p u => ?_, fun _ _ => rfl,
    fun p q m hm => by rw [add_zero, add_zero]; exact hm⟩ fun _ => rfl⟩
  refine Fm.ext rfl (Subtype.ext ?_) (Subtype.ext ?_)
  · change Fm.p1 _ _ ((Fm i.castSucc j.castSucc X).xl p.castSucc u.1) = _
    rw [Fm.p1_xl, eps_castSucc]
    rfl
  · change Fm.p2 _ _ ((Fm i.castSucc j.castSucc X).xl p.castSucc u.1) = _
    rw [Fm.p2_xl, eps_castSucc]
    rfl

end Crossing

/-- The invariants of a positive crossing of old strands applied to a complex are that crossing
applied to the invariants. -/
theorem htpyEquiv_kerLast_positiveEH_tensor (i : Fin (n - 1)) (j : Fin (n + 1 - 1))
    (hij : (j : ℕ) = i) (X : BimoduleComplex k (n + 1)) :
    HtpyEquiv ((positiveEH k (n + 1) j).tensor X).kerLast
      ((positiveEH k n i).tensor X.kerLast) := by
  have e := htpyEquiv_kerLast (positiveEH_tensor k (n + 1) j X)
  rw [show lo (n + 1) j = (lo n i).castSucc from Fin.ext hij,
    show hi (n + 1) j = (hi n i).castSucc from Fin.ext (congrArg (· + 1) hij)] at e
  exact (e.trans (htpyEquiv_kerLast_Fp _ _ X)).trans (positiveEH_tensor k n i X.kerLast).symm

/-- The invariants of a negative crossing of old strands applied to a complex are that crossing
applied to the invariants. -/
theorem htpyEquiv_kerLast_negativeEH_tensor (i : Fin (n - 1)) (j : Fin (n + 1 - 1))
    (hij : (j : ℕ) = i) (X : BimoduleComplex k (n + 1)) :
    HtpyEquiv ((negativeEH k (n + 1) j).tensor X).kerLast
      ((negativeEH k n i).tensor X.kerLast) := by
  have e := htpyEquiv_kerLast (negativeEH_tensor k (n + 1) j X)
  rw [show lo (n + 1) j = (lo n i).castSucc from Fin.ext hij,
    show hi (n + 1) j = (hi n i).castSucc from Fin.ext (congrArg (· + 1) hij)] at e
  exact (e.trans (htpyEquiv_kerLast_Fm _ _ X)).trans (negativeEH_tensor k n i X.kerLast).symm

end FoamCat
