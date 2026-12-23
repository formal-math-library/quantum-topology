import Canon.Lemmas.ClassicalLanglands.DetCohomology.TwoTerm.Along
import Canon.Lemmas.ClassicalLanglands.DetCohomology.TwoTerm.TwistBaseChange
import Canon.Lemmas.LanglandsSpectral.HK.DetTorsion.Cone

/-!
# Inclusions with cokernel in degree zero along semilinear maps

Semilinear maps of an inclusion of complexes to another, a change of base on the larger complexes
and taking classes to classes, take an approximation to one, a resolution if the images of a basis
of the classes are a basis, and the scalar of the twist to its image.

## Main results

* `LanglandsSpectral.imageApprox`
* `LanglandsSpectral.isQuis_imageApprox`, `LanglandsSpectral.twistScalar_imageApprox`
-/

noncomputable section

universe u

open Matrix Module DetCohomology DetCohomology.Inclusion

namespace LanglandsSpectral

variable {R S : Type u} [CommRing R] [CommRing S] {φ : R →+* S}

/-- An additive map that is semilinear takes a combination of columns to that of the images. -/
theorem map_apply_eq_ofColumns {A B : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B]
    [Module S B] {j : A →+ B} (hj : ∀ (r : R) m, j (r • m) = φ r • j m) {n : ℕ}
    (ψ : (Fin n → R) →ₗ[R] A) (c : Fin n → R) :
    j (ψ c) = ofColumns (R := S) (fun i => j (ψ (Pi.single i 1))) (φ ∘ c) := by
  classical
  conv_lhs => rw [← (Pi.basisFun R (Fin n)).sum_repr c]
  simp [ofColumns, Basis.constr_apply_fintype, hj]

variable {M₀ M₁ N₀ N₁ K₀ K₁ L₀ L₁ : Type u} [AddCommGroup M₀] [AddCommGroup M₁]
  [AddCommGroup N₀] [AddCommGroup N₁] [Module R M₀] [Module R M₁] [Module R N₀] [Module R N₁]
  [AddCommGroup K₀] [AddCommGroup K₁] [AddCommGroup L₀] [AddCommGroup L₁] [Module S K₀]
  [Module S K₁] [Module S L₀] [Module S L₁]
  {d : M₀ →ₗ[R] M₁} {d' : N₀ →ₗ[R] N₁} {e : K₀ →ₗ[S] K₁} {e' : L₀ →ₗ[S] L₁}
  {j₀ : M₀ →+ K₀} {j₁ : M₁ →+ K₁}
  (hj₁ : ∀ (r : R) m, j₁ (r • m) = φ r • j₁ m) (hj : ∀ m, e (j₀ m) = j₁ (d m))

/-- The image of an approximation under semilinear maps that commute with the differentials. -/
abbrev imageApprox (a : Approx d) : Approx e where
  cx := a.cx.map φ
  ψ₀ := ofColumns fun i => j₀ (a.ψ₀ (Pi.single i 1))
  ψ₁ := ofColumns fun i => j₁ (a.ψ₁ (Pi.single i 1))
  comm x := LinearMap.congr_fun (ext_single
    (f := e ∘ₗ ofColumns (R := S) fun i => j₀ (a.ψ₀ (Pi.single i 1)))
    (g := ofColumns (R := S) (fun i => j₁ (a.ψ₁ (Pi.single i 1))) ∘ₗ toLin' (a.cx.map φ).d)
    fun i => by
      simp only [LinearMap.comp_apply, toLin'_apply, ofColumns_single, mulVec_single_one]
      rw [hj, a.comm, map_apply_eq_ofColumns hj₁ a.ψ₁, mulVec_single_one]
      rfl) x

variable {I : Inclusion d d'} {J : Inclusion e e'} {T T' : Type u} [AddCommGroup T] [Module R T]
  [AddCommGroup T'] [Module S T'] (P : Classes I T) (Q : Classes J T') {q : T → T'}
  {k₀ : N₀ →+ L₀} {k₁ : N₁ →+ L₁} (hk₀ : φ.IsBaseChangeMap k₀) (hk₁ : φ.IsBaseChangeMap k₁)
  (hk : ∀ m, e' (k₀ m) = k₁ (d' m)) (hi₀ : ∀ m, J.i₀ (j₀ m) = k₀ (I.i₀ m))
  (hi₁ : ∀ m, J.i₁ (j₁ m) = k₁ (I.i₁ m))
  (hq : ∀ (x : Submodule.comap d' (LinearMap.range I.i₁))
    (h : k₀ (x : N₀) ∈ Submodule.comap e' (LinearMap.range J.i₁)),
    Q.cls ⟨k₀ x, h⟩ = q (P.cls x))
  {n : ℕ} (β : Basis (Fin n) R T) (β' : Basis (Fin n) S T') (hβ : ∀ j, β' j = q (β j))

include hk hi₀ hi₁ hq hβ in
/-- Framings of the images exist whose extension is, up to the identity, the image of the
extension. -/
theorem exists_framing_imageApprox {a : Approx d} {F : Framing I a n} 
    (hF : ∀ j, ∃ h : F.τ j ∈ Submodule.comap d' (LinearMap.range I.i₁), P.cls ⟨F.τ j, h⟩ = β j) :
    ∃ G : Framing J (imageApprox hj₁ hj a) n,
      (∀ j, ∃ h : G.τ j ∈ Submodule.comap e' (LinearMap.range J.i₁), Q.cls ⟨G.τ j, h⟩ = β' j) ∧
      G.approx.cx.d = (TwoTerm.map F.approx.cx φ).d ∧
      (∀ i, G.approx.ψ₀ (Pi.single i 1) = k₀ (F.approx.ψ₀ (Pi.single i 1))) ∧
      ∀ i, G.approx.ψ₁ (Pi.single i 1) = k₁ (F.approx.ψ₁ (Pi.single i 1)) := by
  choose hm hc using hF
  have hd : ∀ j, e' (k₀ (F.τ j)) = J.i₁ ((imageApprox hj₁ hj a).ψ₁
      (F.e.map φ *ᵥ Pi.single j 1)) := fun j => by
    rw [hk, F.eq, ← hi₁, map_apply_eq_ofColumns hj₁ a.ψ₁, mulVec_single_one, mulVec_single_one]
    rfl
  obtain ⟨G, hGτ, hGe⟩ := Q.exists_framing_of_lifts (a := imageApprox hj₁ hj a) β'
    (fun j => ⟨k₀ (F.τ j), ⟨_, (hd j).symm⟩⟩)
    (fun j => (hq ⟨F.τ j, hm j⟩ _).trans ((congrArg q (hc j)).trans (hβ j).symm)) (F.e.map φ) hd
  refine ⟨G, fun j => ?_, ?_, fun i => ?_, fun i => ?_⟩
  · rw [hGτ]
    exact ⟨⟨_, (hd j).symm⟩, (hq ⟨F.τ j, hm j⟩ _).trans ((congrArg q (hc j)).trans (hβ j).symm)⟩
  · show (fromBlocks _ G.e 0 _).submatrix _ _ = ((fromBlocks _ F.e 0 _).submatrix _ _).map _
    rw [hGe, ← submatrix_map, fromBlocks_map]
    congr 2
    · ext i j
      simp
    · exact Subsingleton.elim _ _
  · obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    rcases i with i | i
    · rw [single_inl, single_inl, G.approx_ψ₀, F.approx_ψ₀]
      simp only [map_zero, add_zero, ← hi₀]
      simp only [ofColumns_single]
    · rw [single_inr, single_inr, G.approx_ψ₀, F.approx_ψ₀]
      simp only [map_zero, zero_add, ofColumns_single, hGτ]
  · obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    rcases i with i | i
    · rw [single_inl, single_inl, G.approx_ψ₁, F.approx_ψ₁, ← hi₁]
      simp only [ofColumns_single]
    · exact i.elim0

variable [Module.Projective R N₁]

include P Q hk₀ hk₁ hk hi₀ hi₁ hq hβ in
/-- The image of a resolution of the subcomplex is a resolution. -/
theorem isQuis_imageApprox (a : Res d) : (imageApprox hj₁ hj a.1).IsQuis := by
  obtain ⟨F, hF⟩ := P.exists_framing a β
  obtain ⟨G, -, hd, h₀, h₁⟩ :=
    exists_framing_imageApprox hj₁ hj P Q hk hi₀ hi₁ hq β β' hβ hF
  refine isQuis_of_isQuis_framing G ?_
  have h := Approx.isQuis_mapAlong hk₀ hk₁ hk (F.isQuis_approx a.2)
  have e₀ : G.approx.ψ₀ = (F.approx.mapAlong φ hk₀ hk₁ hk).ψ₀ :=
    ext_single fun i => (h₀ i).trans
      (ofColumns_single (R := S) (fun i => k₀ (F.approx.ψ₀ (Pi.single i 1))) i).symm
  have e₁ : G.approx.ψ₁ = (F.approx.mapAlong φ hk₀ hk₁ hk).ψ₁ :=
    ext_single fun i => (h₁ i).trans
      (ofColumns_single (R := S) (fun i => k₁ (F.approx.ψ₁ (Pi.single i 1))) i).symm
  refine ⟨fun x hx hx' => h.inj₀ x ?_ ?_, fun m hm => ?_, fun y m hy => ?_, fun m => ?_⟩
  · exact hd ▸ hx
  · exact e₀ ▸ hx'
  · obtain ⟨x, hx, hx'⟩ := h.surj₀ m hm
    exact ⟨x, hd.symm ▸ hx, e₀.symm ▸ hx'⟩
  · obtain ⟨x, hx⟩ := h.inj₁ y m (e₁ ▸ hy)
    exact ⟨x, hd.symm ▸ hx⟩
  · obtain ⟨y, l, hy⟩ := h.surj₁ m
    exact ⟨y, l, e₁.symm ▸ hy⟩

include hi₀ hi₁ hq hβ in
/-- **The scalar of the twist goes to that of the images.** -/
theorem twistScalar_imageApprox (a : Res d) (ha : (imageApprox hj₁ hj a.1).IsQuis)
    (b : Res d') :
    Q.twistScalar ⟨_, ha⟩ ⟨_, Approx.isQuis_mapAlong hk₀ hk₁ hk b.2⟩ β' =
      φ (P.twistScalar a b β) := by
  obtain ⟨F, hF⟩ := P.exists_framing a β
  obtain ⟨G, hG, hd, h₀, h₁⟩ :=
    exists_framing_imageApprox hj₁ hj P Q hk hi₀ hi₁ hq β β' hβ hF
  rw [Q.twistScalar_eq (a := ⟨_, ha⟩) _ (β := β') (F := G) hG, P.twistScalar_eq b hF, map_mul,
    ← transition_mapAlong hk₀ hk₁ hk]
  congr 1
  · simp [TwoTerm.Hom.extSign]
  let c : Res e' := ⟨_, Approx.isQuis_mapAlong hk₀ hk₁ hk (F.isQuis_approx a.2)⟩
  rw [← transition_mul ⟨G.approx, G.isQuis_approx ha⟩ c]
  refine (congrArg (· * _) ?_).trans (one_mul _)
  have hlift : Approx.IsLift G.approx c.1
      ⟨1, 1, by rw [Matrix.mul_one, Matrix.one_mul]; exact hd.symm⟩ 0 := by
    constructor
    · intro x
      simp only [one_mulVec, LinearMap.zero_apply, add_zero]
      exact (LinearMap.congr_fun (ext_single fun i => (h₀ i).trans
      (ofColumns_single (R := S) (fun i => k₀ (F.approx.ψ₀ (Pi.single i 1))) i).symm) x).symm
    · intro y
      simp only [one_mulVec, LinearMap.zero_apply, map_zero, add_zero]
      exact (LinearMap.congr_fun (ext_single fun i => (h₁ i).trans
      (ofColumns_single (R := S) (fun i => k₁ (F.approx.ψ₁ (Pi.single i 1))) i).symm) y).symm
  rw [← det_eq_transition (a := ⟨G.approx, G.isQuis_approx ha⟩) (b := c) hlift]
  exact TwoTerm.Hom.det_eq_one_of_eq hd _ rfl rfl

end LanglandsSpectral

end
