import Canon.Lemmas.ClassicalLanglands.DetCohomology.TwoTerm.TwistBaseChange
import Canon.Lemmas.LanglandsSpectral.HK.DetTorsion.Cone

/-!
# Two inclusions with cokernels in degree zero in a row

For inclusions of two-term complexes `K → M → N` with the classes of the composite mapping to
those of the second, the classes of the first are the kernel, and the scalar of the composite at a
basis made of one of the kernel and lifts is the product of the two scalars.

## Main results

* `LanglandsSpectral.kerClasses`
* `LanglandsSpectral.twistScalar_tower`
-/

noncomputable section

universe u v

open Matrix Module DetCohomology DetCohomology.Inclusion

namespace LanglandsSpectral

variable {R : Type u} [CommRing R] {M₀ M₁ N₀ N₁ K₀ K₁ : Type v} [AddCommGroup M₀]
  [AddCommGroup M₁] [AddCommGroup N₀] [AddCommGroup N₁] [AddCommGroup K₀] [AddCommGroup K₁]
  [Module R M₀] [Module R M₁] [Module R N₀] [Module R N₁] [Module R K₀] [Module R K₁]
  {d : M₀ →ₗ[R] M₁} {d' : N₀ →ₗ[R] N₁} {d'' : K₀ →ₗ[R] K₁}
  {I : Inclusion d d'} {J : Inclusion d'' d} {L : Inclusion d'' d'}
  {T W : Type*} [AddCommGroup T] [Module R T] [AddCommGroup W] [Module R W]
  (P : Classes I T) (Pc : Classes L W) {q : W →ₗ[R] T}
  (hL₀ : ∀ m, L.i₀ m = I.i₀ (J.i₀ m)) (hL₁ : ∀ m, L.i₁ m = I.i₁ (J.i₁ m))
  (hq : ∀ (x : Submodule.comap d' (LinearMap.range L.i₁))
    (h : (x : N₀) ∈ Submodule.comap d' (LinearMap.range I.i₁)), P.cls ⟨x, h⟩ = q (Pc.cls x))

include hL₁ in
/-- An element with differential in the smallest complex has it in the middle one. -/
theorem comap_range_le :
    Submodule.comap d' (LinearMap.range L.i₁) ≤ Submodule.comap d' (LinearMap.range I.i₁) := by
  rintro x ⟨y, hy⟩
  exact ⟨J.i₁ y, (hL₁ y).symm.trans hy⟩

include hL₁ in
/-- The image in the largest complex of an element of the middle one with differential in the
smallest. -/
theorem map_mem_comap (m : Submodule.comap d (LinearMap.range J.i₁)) :
    I.i₀ (m : M₀) ∈ Submodule.comap d' (LinearMap.range L.i₁) := by
  obtain ⟨m, y, hy⟩ := m
  exact ⟨y, by rw [hL₁, hy, I.comm]⟩

/-- The classes of the composite of an element of the middle complex. -/
def composedClass (hL₁ : ∀ m, L.i₁ m = I.i₁ (J.i₁ m)) :
    Submodule.comap d (LinearMap.range J.i₁) →ₗ[R] W :=
  Pc.cls ∘ₗ (I.i₀ ∘ₗ Submodule.subtype _).codRestrict _ (map_mem_comap hL₁)

include hq in
/-- The class of the composite of an element of the middle complex is in the kernel. -/
theorem composedClass_mem_ker (m : Submodule.comap d (LinearMap.range J.i₁)) :
    composedClass Pc hL₁ m ∈ LinearMap.ker q := by
  rw [LinearMap.mem_ker]
  have h := map_mem_comap (I := I) hL₁ m
  refine Eq.trans (hq ⟨_, h⟩ (comap_range_le hL₁ h)).symm ?_
  exact P.cls_i₀ _ _

/-- The classes of the first inclusion are the kernel of the map of classes. -/
def kerClasses : Classes J (LinearMap.ker q) where
  cls := (composedClass Pc hL₁).codRestrict _ (composedClass_mem_ker P Pc hL₁ hq)
  surjective w := by
    obtain ⟨x, hx⟩ := Pc.surjective (w : W)
    obtain ⟨m, hm⟩ := (P.ker ⟨x, comap_range_le hL₁ x.2⟩).1 (by rw [hq x, hx]; exact w.2)
    have hm' : I.i₀ m = (x : N₀) := hm
    obtain ⟨y, hy⟩ := x.2
    refine ⟨⟨m, y, I.injective₁ ?_⟩, Subtype.ext ?_⟩
    · rw [← hL₁, hy, ← I.comm, hm']
    · refine Eq.trans ?_ hx
      exact congrArg Pc.cls (Subtype.ext hm')
  ker m := by
    rw [Subtype.ext_iff]
    refine Iff.trans (Pc.ker _) ⟨?_, ?_⟩
    · rintro ⟨z, hz⟩
      exact ⟨z, I.injective₀ (by rw [← hL₀]; exact hz)⟩
    · rintro ⟨z, hz⟩
      exact ⟨z, by
        rw [hL₀, hz]
        rfl⟩

/-- A map between complexes that differ by renumbering degree `0` has determinant `1`. -/
theorem det_eq_one_of_cast {m m' n : ℕ} (h : m = m') {X : Matrix (Fin n) (Fin m) R}
    {Y : Matrix (Fin n) (Fin m') R} (hXY : Y.submatrix id (Fin.cast h) = X)
    (f : TwoTerm.Hom ⟨m, n, X⟩ ⟨m', n, Y⟩)
    (h₀ : f.f₀ = (1 : Matrix (Fin m') (Fin m') R).submatrix id (Fin.cast h)) (h₁ : f.f₁ = 1) :
    f.det = 1 := by
  subst h
  exact TwoTerm.Hom.det_eq_one_of_eq hXY.symm f (h₀.trans (by ext; rfl)) h₁

/-- **The scalar of a composite is the product of the scalars**, at a basis made of one of the
kernel and lifts of one of the classes of the second inclusion. -/
theorem twistScalar_tower {n n' : ℕ} (γ : Basis (Fin n') R (LinearMap.ker q))
    (β : Basis (Fin n) R T) (δ : Basis (Fin (n' + n)) R W)
    (hδ₁ : ∀ i, δ (Fin.castAdd n i) = (γ i : W)) (hδ₂ : ∀ j, q (δ (Fin.natAdd n' j)) = β j)
    (a'' : Res d'') (a : Res d) (b : Res d') :
    Pc.twistScalar a'' b δ =
      (kerClasses P Pc hL₀ hL₁ hq).twistScalar a'' a γ * P.twistScalar a b β := by
  set Q := kerClasses P Pc hL₀ hL₁ hq
  obtain ⟨G, hG⟩ := Q.exists_framing a'' γ
  let g : Res d := ⟨G.approx, G.isQuis_approx a''.2⟩
  obtain ⟨H', hH'⟩ := Pc.exists_framing a'' δ
  choose hGm hGc using hG
  choose hHm hHc using hH'
  let τ : Fin n → Submodule.comap d' (LinearMap.range I.i₁) :=
    fun j => ⟨H'.τ (Fin.natAdd n' j), comap_range_le hL₁ (hHm _)⟩
  let e : Matrix (Fin g.1.cx.rk₁) (Fin n) R :=
    (fromRows (H'.e.submatrix id (Fin.natAdd n')) (0 : Matrix (Fin 0) (Fin n) R)).submatrix
      finSumFinEquiv.symm id
  obtain ⟨F, hFτ, hFe⟩ := P.exists_framing_of_lifts (a := g.1) β τ
    (fun j => (hq ⟨_, hHm _⟩ _).trans ((congrArg q (hHc _)).trans (hδ₂ j))) e fun j => by
      have he : e *ᵥ Pi.single j 1 =
          Sum.elim (H'.e *ᵥ Pi.single (Fin.natAdd n' j) 1) (0 : Fin 0 → R) ∘
            finSumFinEquiv.symm := by
        ext i
        obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i
        · simp [e, -finSumFinEquiv_apply_left]
        · exact i.elim0
      rw [he, G.approx_ψ₁]
      exact (H'.eq _).trans (hL₁ _)
  let τ' : Fin (n' + n) → Submodule.comap d' (LinearMap.range L.i₁) :=
    Fin.append (fun i => ⟨I.i₀ (G.τ i), map_mem_comap hL₁ ⟨_, hGm i⟩⟩)
      fun j => ⟨H'.τ (Fin.natAdd n' j), hHm _⟩
  let e' : Matrix (Fin a''.1.cx.rk₁) (Fin (n' + n)) R :=
    Matrix.of fun i => Fin.append (G.e i) fun j => H'.e i (Fin.natAdd n' j)
  obtain ⟨H, hHτ, hHe⟩ := Pc.exists_framing_of_lifts (a := a''.1) δ τ'
    (Fin.addCases (fun i => by
      simp only [τ', Fin.append_left, hδ₁]
      exact congrArg Subtype.val (hGc i)) fun j => by
      simp only [τ', Fin.append_right]
      exact hHc _) e'
    (Fin.addCases (fun i => by
      simp only [τ', Fin.append_left]
      rw [hL₁, I.comm, G.eq]
      congr 3
      ext l
      simp [e']) fun j => by
      simp only [τ', Fin.append_right]
      rw [H'.eq]
      congr 2
      ext l
      simp [e'])
  have hPF : P.IsFramingOf β F := fun j => by
    rw [hFτ]
    exact ⟨(τ j).2, (hq ⟨_, hHm _⟩ _).trans ((congrArg q (hHc _)).trans (hδ₂ j))⟩
  have hPH : Pc.IsFramingOf δ H := fun j => by
    rw [hHτ]
    refine ⟨(τ' j).2, Fin.addCases (fun i => ?_) (fun i => ?_) j⟩
    · simp only [τ', Fin.append_left, hδ₁]
      exact congrArg Subtype.val (hGc i)
    · simp only [τ', Fin.append_right]
      exact hHc _
  rw [Pc.twistScalar_eq b hPH, Q.twistScalar_eq a fun j => ⟨hGm j, hGc j⟩,
    P.twistScalar_change a g b b β β, transition_self, β.det_self, mul_one, mul_one,
    P.twistScalar_eq (a := g) b hPF]
  -- the two extensions differ by renumbering
  let hh : Res d' := ⟨H.approx, H.isQuis_approx a''.2⟩
  let ff : Res d' := ⟨F.approx, F.isQuis_approx g.2⟩
  have hcast : a''.1.cx.rk₀ + (n' + n) = a''.1.cx.rk₀ + n' + n := (add_assoc _ _ _).symm
  have hin₁ : ∀ i, Fin.cast hcast (finSumFinEquiv (Sum.inl i)) =
      finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inl i))) := fun i => Fin.ext (by simp)
  have hin₂ : ∀ i, Fin.cast hcast (finSumFinEquiv (Sum.inr (Fin.castAdd n i))) =
      finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inr i))) := fun i => Fin.ext (by simp)
  have hin₃ : ∀ j, Fin.cast hcast (finSumFinEquiv (Sum.inr (Fin.natAdd n' j))) =
      finSumFinEquiv (Sum.inr j) := fun j => Fin.ext (by simp [add_assoc])
  have hd : ff.1.cx.d.submatrix id (Fin.cast hcast) = hh.1.cx.d := by
    ext i j
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    rcases i with i | i
    swap
    · exact i.elim0
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
    simp only [ff, hh, g, Framing.approx, submatrix_apply, id_eq]
    rcases j with j | j
    · rw [hin₁]
      show fromBlocks _ _ _ _ (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl
        (finSumFinEquiv (Sum.inl i))))) _ = _
      simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right]
    · refine Fin.addCases (fun l => ?_) (fun l => ?_) j
      · rw [hin₂]
        show fromBlocks _ _ _ _ (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl
          (finSumFinEquiv (Sum.inl i))))) _ = _
        simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, hHe, e']
      · rw [hin₃]
        show fromBlocks _ _ _ _ (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl
          (finSumFinEquiv (Sum.inl i))))) _ = _
        simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, hHe, e', hFe, e]
  let P₀ : Matrix (Fin ff.1.cx.rk₀) (Fin hh.1.cx.rk₀) R :=
    (1 : Matrix (Fin ff.1.cx.rk₀) (Fin ff.1.cx.rk₀) R).submatrix id (Fin.cast hcast)
  have hP₀ : ∀ i, P₀ *ᵥ Pi.single i 1 = Pi.single (Fin.cast hcast i) 1 := fun i => by
    ext l
    simp [P₀, Matrix.one_apply, Pi.single_apply]
  have hlift : Approx.IsLift hh.1 ff.1 ⟨P₀, 1, by
      rw [Matrix.one_mul, ← hd]
      ext i j
      simp [P₀, Matrix.mul_apply, Matrix.one_apply]⟩ 0 := by
    constructor
    · intro x
      simp only [LinearMap.zero_apply, add_zero]
      refine LinearMap.congr_fun (ext_single (f := ff.1.ψ₀ ∘ₗ toLin' P₀) (g := hh.1.ψ₀)
        fun i => ?_) x
      rw [LinearMap.comp_apply, toLin'_apply, hP₀]
      obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
      rcases i with i | i
      · rw [hin₁, single_inl, F.approx_ψ₀, single_inl, single_inl, G.approx_ψ₀, H.approx_ψ₀]
        simp [hL₀]
      · refine Fin.addCases (fun l => ?_) (fun l => ?_) i
        · rw [hin₂, single_inl, F.approx_ψ₀, single_inr, single_inr, G.approx_ψ₀, H.approx_ψ₀]
          simp [ofColumns_single, hHτ, τ']
        · rw [hin₃, single_inr, F.approx_ψ₀, single_inr, H.approx_ψ₀]
          simp [ofColumns_single, hHτ, hFτ, τ', τ]
    · intro y
      simp only [one_mulVec, LinearMap.zero_apply, map_zero, add_zero]
      obtain ⟨y, rfl⟩ := H.exists_pair₁ y
      rw [H.approx_ψ₁, hL₁, ← G.approx_ψ₁, ← F.approx_ψ₁]
      congr 1
      ext i
      obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
      rcases i with i | i
      · obtain ⟨i | i, rfl⟩ :=
          (finSumFinEquiv (m := a''.1.cx.rk₁) (n := 0)).surjective i
        · simp [-finSumFinEquiv_apply_left]
          rfl
        · exact i.elim0
      · exact i.elim0
  have h1 : transition hh ff = 1 := by
    rw [← det_eq_transition hlift]
    exact det_eq_one_of_cast hcast hd _ rfl rfl
  have h2 : transition hh b = transition ff b := by
    rw [← transition_mul hh ff b, h1, one_mul]
  show _ * transition hh b = _ * _ * (transition a g * (_ * transition ff b))
  rw [h2]
  have h3 := transition_mul g a g
  rw [transition_self] at h3
  have hs : TwoTerm.Hom.extSign a''.1.cx (TwoTerm.degreeZero R n') *
      TwoTerm.Hom.extSign g.1.cx (TwoTerm.degreeZero R n) =
        TwoTerm.Hom.extSign a''.1.cx (TwoTerm.degreeZero R (n' + n)) := by
    simp [TwoTerm.Hom.extSign, g, ← pow_add, mul_add]
  linear_combination (-(transition ff b)) * hs - (TwoTerm.Hom.extSign a''.1.cx
    (TwoTerm.degreeZero R n') * TwoTerm.Hom.extSign g.1.cx (TwoTerm.degreeZero R n) *
      transition ff b) * h3

end LanglandsSpectral

end
