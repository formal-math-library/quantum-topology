import Canon.Lemmas.Soergel.Monoidal
import Canon.Lemmas.Soergel.TwistedTensor
import Canon.Lemmas.Soergel.Yified.HFour

/-!
# The associator of complexes with dot-sliding homotopies

A triple tensor product of complexes with operators that satisfy `Soergel.IsTwistedAction` has two
bracketings. The associator takes the `ξ i` of one to those of the other, and each `u l` to one
that differs by the boundary of a sum of terms in which a homotopy of every factor occurs.

## Main results

* `FurtherTheory.assoc_tensorHomotopy`: the two bracketings have the same `ξ`.
* `FurtherTheory.exists_assoc_tensorHigher`: their `u` are homotopic.
-/

open TensorProduct Soergel BimoduleComplex

noncomputable section

namespace FurtherTheory

section Ring

variable {A : Type*} [Ring A] {d e f g X Y Z W : A}

/-- For homotopies `e`, `f`, `g` of `X - Y`, `Y - Z`, `Z - W`, the terms in two homotopies of the
two bracketings differ by the boundary of the term in all three. -/
theorem hThree_sub_eq_boundary_hFour (hXY : Commute X Y) (hXZ : Commute X Z) (hXW : Commute X W)
    (hYZ : Commute Y Z) (hYW : Commute Y W) (hZW : Commute Z W) (hdX : Commute d X)
    (hdY : Commute d Y) (hdZ : Commute d Z) (hdW : Commute d W) (heY : Commute e Y)
    (heZ : Commute e Z) (heW : Commute e W) (hfZ : Commute f Z) (hfW : Commute f W)
    (hde : d * e + e * d = X - Y) (hdf : d * f + f * d = Y - Z) (hdg : d * g + g * d = Z - W)
    (l : ℕ) :
    hThree l X Y Z * (e * f) + hThree l X Z W * ((e + f) * g) -
        (hThree l X Y W * (e * (f + g)) + hThree l Y Z W * (f * g)) =
      d * (hFour l X Y Z W * (e * f * g)) + hFour l X Y Z W * (e * f * g) * d := by
  obtain ⟨h1, h2, h3⟩ := hFour_mul hXY hXZ hXW hYZ hYW hZW l
  have h4 : e * (Y - Z) = (Y - Z) * e := (heY.sub_right heZ).eq
  have h5 : e * f * (Z - W) = (Z - W) * (e * f) :=
    ((heZ.sub_right heW).mul_left (hfZ.sub_right hfW)).eq
  have hd : d * (e * f * g) + e * f * g * d =
      (X - Y) * (f * g) - (Y - Z) * (e * g) + (Z - W) * (e * f) := by
    calc d * (e * f * g) + e * f * g * d
        = (d * e + e * d) * (f * g) - e * (d * f + f * d) * g + e * f * (d * g + g * d) := by
          noncomm_ring
      _ = _ := by rw [hde, hdf, hdg, h4, h5]; noncomm_ring
  rw [← mul_assoc d, (commute_hFour hdX hdY hdZ hdW l).eq, mul_assoc, mul_assoc (hFour l X Y Z W),
    ← mul_add, hd, mul_add (hFour l X Y Z W), mul_sub (hFour l X Y Z W),
    ← mul_assoc (hFour l X Y Z W) (X - Y), ← mul_assoc (hFour l X Y Z W) (Y - Z),
    ← mul_assoc (hFour l X Y Z W) (Z - W), h1, h2, h3]
  noncomm_ring

end Ring

variable {k : Type} [CommRing k] {n : ℕ} {M N P : BimoduleComplex k n}

theorem hasBidegree_hFour {x y z w : Module.End k M.carrier} (hx : M.HasBidegree x 2 0)
    (hy : M.HasBidegree y 2 0) (hz : M.HasBidegree z 2 0) (hw : M.HasBidegree w 2 0) :
    ∀ l : ℕ, M.HasBidegree (hFour l x y z w) (2 * l - 6) 0
  | 0 => hasBidegree_zero
  | l + 1 => ((hasBidegree_hThree hy hz hw l).of_eq (by push_cast; ring) rfl).add
      ((hx.mul (hasBidegree_hFour hx hy hz hw l)).of_eq (by push_cast; ring) (by ring))

section Factors

/-- The anticommutator of the differential with an odd operator on the first factor. -/
theorem anticommutator_tensorLeftEnd {f g : M.rightCentralizer}
    (hs : M.sign * (f : Module.End k M.carrier) = -((f : Module.End k M.carrier) * M.sign))
    (h : M.d * (f : Module.End k M.carrier) + (f : Module.End k M.carrier) * M.d = g) :
    (M.tensor N).d * tensorLeftEnd M N f + tensorLeftEnd M N f * (M.tensor N).d =
      tensorLeftEnd M N g :=
  tensor_ext M N fun m m' => by
    have h1 := LinearMap.congr_fun hs m
    have h2 := LinearMap.congr_fun h m
    simp only [Module.End.mul_apply, LinearMap.neg_apply, LinearMap.add_apply] at h1 h2
    simp only [LinearMap.add_apply, Module.End.mul_apply, tensorLeftEnd_tmul, tensor_d_tmul,
      map_add]
    rw [h1, ← h2, BimoduleComplex.add_tmul, BimoduleComplex.neg_tmul]
    abel

/-- The anticommutator of the differential with an operator on the second factor preceded by the
sign of the first. -/
theorem anticommutator_tensorRightEnd {f g : N.leftCentralizer}
    (h : N.d * (f : Module.End k N.carrier) + (f : Module.End k N.carrier) * N.d = g) :
    (M.tensor N).d * (tensorSign M N * tensorRightEnd M N f) +
        tensorSign M N * tensorRightEnd M N f * (M.tensor N).d =
      tensorRightEnd M N g :=
  tensor_ext M N fun m m' => by
    have h1 := LinearMap.congr_fun (hasBidegree_d.sign_anticomm (M := M) odd_one) m
    have h2 := LinearMap.congr_fun h m'
    simp only [Module.End.mul_apply, LinearMap.neg_apply, LinearMap.add_apply] at h1 h2
    simp only [LinearMap.add_apply, Module.End.mul_apply, tensorSign, tensorLeftEnd_tmul,
      tensorRightEnd_tmul, tensor_d_tmul, map_add, sign_sign_apply, h1]
    rw [← h2, BimoduleComplex.tmul_add, BimoduleComplex.neg_tmul]
    abel

/-- An operator on the first factor that commutes with its differential and sign commutes with
the differential. -/
theorem commute_d_tensorLeftEnd {f : M.rightCentralizer}
    (hd : Commute M.d (f : Module.End k M.carrier))
    (hs : Commute M.sign (f : Module.End k M.carrier)) :
    Commute (M.tensor N).d (tensorLeftEnd M N f) :=
  tensor_ext M N fun m m' => by
    have h1 := LinearMap.congr_fun hd.eq m
    have h2 := LinearMap.congr_fun hs.eq m
    simp only [Module.End.mul_apply] at h1 h2
    simp only [Module.End.mul_apply, tensorLeftEnd_tmul, tensor_d_tmul, map_add, h1, h2]

/-- An operator on the second factor that commutes with its differential commutes with the
differential. -/
theorem commute_d_tensorRightEnd {f : N.leftCentralizer}
    (hd : Commute N.d (f : Module.End k N.carrier)) :
    Commute (M.tensor N).d (tensorRightEnd M N f) :=
  tensor_ext M N fun m m' => by
    have h1 := LinearMap.congr_fun hd.eq m'
    simp only [Module.End.mul_apply] at h1
    simp only [Module.End.mul_apply, tensorRightEnd_tmul, tensor_d_tmul, map_add, h1]

end Factors

section Maps

variable (M N)

/-- An operator on the first factor as an operator that commutes with the right variables. -/
def leftToRight : M.rightCentralizer →ₐ[k] (M.tensor N).rightCentralizer :=
  (tensorLeftEnd M N).codRestrict _ fun _ =>
    mem_rightCentralizer.mpr fun _ => tensor_ext M N fun _ _ => rfl

/-- An operator on the second factor as an operator that commutes with the right variables. -/
def rightToRight : N.biCentralizer →ₐ[k] (M.tensor N).rightCentralizer :=
  ((tensorRightEnd M N).comp (Subalgebra.inclusion inf_le_left)).codRestrict _ fun g =>
    mem_rightCentralizer.mpr fun i => tensor_ext M N fun m m' =>
      congrArg (tmul M N m) (LinearMap.congr_fun (mem_rightCentralizer.mp g.2.2 i).eq m')

/-- An operator on the first factor as an operator that commutes with the left variables. -/
def leftToLeft : M.biCentralizer →ₐ[k] (M.tensor N).leftCentralizer :=
  ((tensorLeftEnd M N).comp (Subalgebra.inclusion inf_le_right)).codRestrict _ fun g =>
    mem_leftCentralizer.mpr fun i => tensor_ext M N fun m m' =>
      congrArg (tmul M N · m') (LinearMap.congr_fun (mem_leftCentralizer.mp g.2.1 i).eq m)

/-- An operator on the second factor as an operator that commutes with the left variables. -/
def rightToLeft : N.leftCentralizer →ₐ[k] (M.tensor N).leftCentralizer :=
  (tensorRightEnd M N).codRestrict _ fun _ =>
    mem_leftCentralizer.mpr fun _ => tensor_ext M N fun _ _ => rfl

end Maps

section Associator

variable {σ τ ρ : Equiv.Perm (Fin n)} {ξ : Fin n → Module.End k M.carrier}
  {u : ℕ → Module.End k M.carrier} {η : Fin n → Module.End k N.carrier}
  {v : ℕ → Module.End k N.carrier} {ζ : Fin n → Module.End k P.carrier}
  {w : ℕ → Module.End k P.carrier} {a : ℕ → Module.End k (M.tensor N).carrier}
  {b : ℕ → Module.End k (N.tensor P).carrier}
  (hS : IsTwistedAction σ M.xl M.xr M.d ξ u (fun _ => ⊤) ⊤)
  (hT : IsTwistedAction τ N.xl N.xr N.d η v (fun _ => ⊤) ⊤)
  (hU : IsTwistedAction ρ P.xl P.xr P.d ζ w (fun _ => ⊤) ⊤)
  (hST : IsTwistedAction (τ * σ) (M.tensor N).xl (M.tensor N).xr (M.tensor N).d
    (tensorHomotopy hS hT) a (fun _ => ⊤) ⊤)
  (hTU : IsTwistedAction (ρ * τ) (N.tensor P).xl (N.tensor P).xr (N.tensor P).d
    (tensorHomotopy hT hU) b (fun _ => ⊤) ⊤)

/-- The two bracketings of a triple tensor product have the same homotopies `ξ`. -/
theorem assoc_tensorHomotopy (i : Fin n) :
    (assocEquiv M N P).conjAlgEquiv k (tensorHomotopy hST hU i) = tensorHomotopy hS hTU i := by
  refine tensor_ext_right M N P fun m m' p => ?_
  simp only [LinearEquiv.conjAlgEquiv_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [show (assocEquiv M N P).symm (tmul M (N.tensor P) m (tmul N P m' p)) =
    tmul (M.tensor N) P (tmul M N m m') p from rfl]
  simp only [tensorHomotopy, tensorSign, LinearMap.add_apply, Module.End.mul_apply,
    tensorLeftEnd_tmul, tensorRightEnd_tmul, tensor_sign_tmul, BimoduleComplex.add_tmul,
    BimoduleComplex.tmul_add, map_add, assocEquiv_tmul, Equiv.Perm.mul_apply]
  abel

include hST hTU in
/-- The higher homotopies of the two bracketings of a triple tensor product differ by the
boundary of a bimodule map of bidegree `(2 l, -3)`. -/
theorem exists_assoc_tensorHigher (bS : ∀ i, M.HasBidegree (ξ i) 2 (-1))
    (bT : ∀ i, N.HasBidegree (η i) 2 (-1)) (bU : ∀ i, P.HasBidegree (ζ i) 2 (-1)) {l : ℕ}
    (ha : a l = tensorHigher hS hT l) (hb : b l = tensorHigher hT hU l) :
    ∃ H : Module.End k (M.tensor (N.tensor P)).carrier,
      H ∈ (M.tensor (N.tensor P)).biCentralizer ∧
      (M.tensor (N.tensor P)).HasBidegree H (2 * l) (-3) ∧
      (assocEquiv M N P).conjAlgEquiv k (tensorHigher hST hU l) - tensorHigher hS hTU l =
        (M.tensor (N.tensor P)).d * H + H * (M.tensor (N.tensor P)).d := by
  let L := tensorLeftEnd M (N.tensor P)
  let R := tensorRightEnd M (N.tensor P)
  let Φ := ((assocEquiv M N P).conjAlgEquiv k).toAlgHom.comp (tensorLeftEnd (M.tensor N) P)
  let qL := leftToRight M N
  let qR := rightToRight M N
  let rL := leftToLeft N P
  let rR := rightToLeft N P
  let sM : M.rightCentralizer := ⟨M.sign, M.sign_mem_rightCentralizer⟩
  let sN : N.biCentralizer :=
    ⟨N.sign, mem_leftCentralizer.mpr N.sign_comp_xl, N.sign_mem_rightCentralizer⟩
  let xi i : M.rightCentralizer := ⟨ξ i, xi_mem_rightCentralizer hS i⟩
  let et j : N.biCentralizer := ⟨η j, xi_mem_leftCentralizer hT j, xi_mem_rightCentralizer hT j⟩
  let ze j : P.leftCentralizer := ⟨ζ j, xi_mem_leftCentralizer hU j⟩
  let u' : M.rightCentralizer := ⟨u l, u_mem_rightCentralizer hS l⟩
  let v' : N.biCentralizer := ⟨v l, u_mem_leftCentralizer hT l, u_mem_rightCentralizer hT l⟩
  let w' : P.leftCentralizer := ⟨w l, u_mem_leftCentralizer hU l⟩
  let xM i : M.rightCentralizer := ⟨M.xl i, M.xl_mem_rightCentralizer i⟩
  let yM i : M.rightCentralizer := ⟨M.xr i, M.xr_mem_rightCentralizer i⟩
  let xN i : N.biCentralizer := ⟨N.xl i, N.xl_mem_leftCentralizer i, N.xl_mem_rightCentralizer i⟩
  let yN i : N.biCentralizer := ⟨N.xr i, N.xr_mem_leftCentralizer i, N.xr_mem_rightCentralizer i⟩
  let xP i : P.leftCentralizer := ⟨P.xl i, P.xl_mem_leftCentralizer i⟩
  let yP i : P.leftCentralizer := ⟨P.xr i, P.xr_mem_leftCentralizer i⟩
  let d := (M.tensor (N.tensor P)).d
  let e i := L (xi i)
  let f i := L sM * R (rL (et (σ i)))
  let g i := L sM * R (rL sN * rR (ze (τ (σ i))))
  let X i := L (xM i)
  let Y i := R (rL (xN (σ i)))
  let Z i := R (rL (yN (τ (σ i))))
  let W i := R (rR (yP (ρ (τ (σ i)))))
  -- the images of the basic operators of the left bracketing
  have conj : ∀ (q : (M.tensor N).rightCentralizer) (B : Module.End k _),
      (∀ m m' p, assocEquiv M N P (tensorLeftEnd (M.tensor N) P q
        (tmul (M.tensor N) P (tmul M N m m') p)) = B (tmul M (N.tensor P) m (tmul N P m' p))) →
      Φ q = B := fun q B h => tensor_ext_right M N P fun m m' p => h m m' p
  have φL : ∀ a, Φ (qL a) = L a := fun a => conj _ _ fun _ _ _ => rfl
  have φR : ∀ b, Φ (qR b) = R (rL b) := fun b => conj _ _ fun _ _ _ => rfl
  have φsign : Φ ⟨(M.tensor N).sign, (M.tensor N).sign_mem_rightCentralizer⟩ =
      L sM * R (rL sN) := conj _ _ fun m m' p => by
    rw [tensorLeftEnd_tmul, tensor_sign_tmul, assocEquiv_tmul]
    rfl
  have φξ : ∀ i, Φ ⟨_, xi_mem_rightCentralizer hST i⟩ = e i + f i := fun i => by
    rw [show (⟨_, xi_mem_rightCentralizer hST i⟩ : (M.tensor N).rightCentralizer) =
      qL (xi i) + qL sM * qR (et (σ i)) from Subtype.ext rfl, map_add, map_mul, φL, φL, φR]
  have φu : Φ ⟨_, u_mem_rightCentralizer hST l⟩ =
      L u' + R (rL v') + ∑ i, hThree l (X i) (Y i) (Z i) * (e i * f i) := by
    rw [show (⟨_, u_mem_rightCentralizer hST l⟩ : (M.tensor N).rightCentralizer) =
        qL u' + qR v' + ∑ i, hThree l (qL (xM i)) (qL (yM (σ i))) (qR (yN (τ (σ i)))) *
          (qL (xi i) * (qL sM * qR (et (σ i)))) from Subtype.ext (ha.trans (by
            have hv := map_hThree (M.tensor N).rightCentralizer.val l
            simp only [Subalgebra.coe_val] at hv
            simp only [Subalgebra.coe_add, AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul, hv]
            rfl))]
    simp only [map_add, map_sum, map_mul, map_hThree, φL, φR]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [show L (yM (σ i)) = Y i from
      tensor_ext_right M N P fun m m' p => xr_tmul M (N.tensor P) (σ i) m (tmul N P m' p)]
  have φR' : ∀ c : P.leftCentralizer, (assocEquiv M N P).conjAlgEquiv k
      (tensorRightEnd (M.tensor N) P c) = R (rR c) :=
    fun c => tensor_ext_right M N P fun _ _ _ => rfl
  have hl : (assocEquiv M N P).conjAlgEquiv k (tensorHigher hST hU l) =
      L u' + R (rL v') + ∑ i, hThree l (X i) (Y i) (Z i) * (e i * f i) + R (rR w') +
        ∑ i, hThree l (X i) (Z i) (W i) * ((e i + f i) * g i) := by
    simp only [tensorHigher, tensorSign, map_add, map_sum, map_mul, map_hThree, φR']
    change Φ _ + _ + ∑ i, hThree l (Φ _) (Φ _) _ * (Φ _ * (Φ _ * _)) = _
    rw [φu, φsign]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [φξ i, mul_assoc (L sM), ← map_mul R, conj _ (X i) fun _ _ _ => rfl,
      conj _ (Z i) fun _ _ _ => rfl]
    rfl
  have hR : ∀ F G : (N.tensor P).leftCentralizer, L sM * R F * (L sM * R G) = R F * R G := by
    intro F G
    rw [(commute_tensorLeftEnd_tensorRightEnd M (N.tensor P) sM F).eq, mul_assoc,
      ← mul_assoc (L sM), ← map_mul L, show sM * sM = 1 from Subtype.ext M.sign_mul_sign, map_one,
      one_mul]
  have ψξ : ∀ j, (⟨_, xi_mem_leftCentralizer hTU j⟩ : (N.tensor P).leftCentralizer) =
      rL (et j) + rL sN * rR (ze (τ j)) := fun j => Subtype.ext rfl
  have hr : tensorHigher hS hTU l =
      L u' + (R (rL v') + R (rR w') + ∑ i, hThree l (Y i) (Z i) (W i) * (f i * g i)) +
        ∑ i, hThree l (X i) (Y i) (W i) * (e i * (f i + g i)) := by
    simp only [tensorHigher, tensorSign]
    rw [show (⟨_, u_mem_leftCentralizer hTU l⟩ : (N.tensor P).leftCentralizer) = rL v' + rR w' +
        ∑ j, hThree l (rL (xN j)) (rL (yN (τ j))) (rR (yP (ρ (τ j)))) *
          (rL (et j) * (rL sN * rR (ze (τ j)))) from Subtype.ext (hb.trans (by
            have hv := map_hThree (N.tensor P).leftCentralizer.val l
            simp only [Subalgebra.coe_val] at hv
            simp only [Subalgebra.coe_add, AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul, hv]
            rfl))]
    simp only [map_add, map_sum, map_mul, map_hThree]
    refine congrArg₂ _ (congrArg _ (congrArg _ ?_)) (Finset.sum_congr rfl fun i _ => ?_)
    · refine (Equiv.sum_comp σ _).symm.trans (Finset.sum_congr rfl fun i _ => ?_)
      simp only [Y, Z, W, f, g, hR]
      simp only [R, map_mul]
    · rw [ψξ, map_add, mul_add (L _), show L (yM (σ i)) = Y i from
        tensor_ext_right M N P fun m m' p => xr_tmul M (N.tensor P) (σ i) m (tmul N P m' p)]
      rw [show R ⟨(N.tensor P).xr ((ρ * τ) (σ i)),
          (N.tensor P).xr_mem_leftCentralizer ((ρ * τ) (σ i))⟩ = W i from
        tensor_ext_right M N P fun _ _ _ => rfl]
  have hLR := commute_tensorLeftEnd_tensorRightEnd M (N.tensor P)
  have hxl : ∀ j, L (xM j) = (M.tensor (N.tensor P)).xl j :=
    fun j => tensor_ext_right M N P fun _ _ _ => rfl
  have hxr : ∀ j, R (rR (yP j)) = (M.tensor (N.tensor P)).xr j :=
    fun j => tensor_ext_right M N P fun _ _ _ => rfl
  have hYM : ∀ i, L (yM (σ i)) = Y i := fun i =>
    tensor_ext_right M N P fun m m' p => xr_tmul M (N.tensor P) (σ i) m (tmul N P m' p)
  have sR : ∀ c, Commute (L sM) (R c) := fun c => hLR sM c
  have hXY : ∀ i, Commute (X i) (Y i) := fun i => hLR _ _
  have hXZ : ∀ i, Commute (X i) (Z i) := fun i => hLR _ _
  have hXW : ∀ i, Commute (X i) (W i) := fun i => hLR _ _
  have hYZ : ∀ i, Commute (Y i) (Z i) := fun i =>
    ((show Commute (xN (σ i)) (yN (τ (σ i))) from
      Subtype.ext (N.xl_xr_comm _ _)).map rL).map R
  have hYW : ∀ i, Commute (Y i) (W i) := fun i => by
    refine Commute.map ?_ R
    exact Subtype.ext (tensor_ext N P fun _ _ => rfl)
  have hZW : ∀ i, Commute (Z i) (W i) := fun i => by
    refine Commute.map ?_ R
    exact Subtype.ext (tensor_ext N P fun _ _ => rfl)
  have hdX : ∀ i, Commute d (X i) := fun i =>
    commute_d_tensorLeftEnd (M.d_xl i) (M.sign_comp_xl i)
  have hdY : ∀ i, Commute d (Y i) := fun i =>
    commute_d_tensorRightEnd (commute_d_tensorLeftEnd (N.d_xl _) (N.sign_comp_xl _))
  have hdZ : ∀ i, Commute d (Z i) := fun i =>
    commute_d_tensorRightEnd (commute_d_tensorLeftEnd (N.d_xr _) (N.sign_comp_xr _))
  have hdW : ∀ i, Commute d (W i) := fun i =>
    commute_d_tensorRightEnd (commute_d_tensorRightEnd (P.d_xr _))
  have heY : ∀ i, Commute (e i) (Y i) := fun i => hYM i ▸
    (show Commute (xi i) (yM (σ i)) from Subtype.ext (hS.y_ξ (σ i) i).eq.symm).map L
  have hηy : ∀ j m, Commute (rL (et j)) (rL (yN m)) := fun j m =>
    (show Commute (et j) (yN m) from Subtype.ext (hT.y_ξ m j).eq.symm).map rL
  have hηW : ∀ j m, Commute (rL (et j)) (rR (yP m)) := fun j m =>
    Subtype.ext (tensor_ext N P fun _ _ => rfl)
  have hfZ : ∀ i, Commute (f i) (Z i) := fun i => (sR _).mul_left ((hηy _ _).map R)
  have hfW : ∀ i, Commute (f i) (W i) := fun i => (sR _).mul_left ((hηW _ _).map R)
  have hde : ∀ i, d * e i + e i * d = X i - Y i := fun i => by
    rw [← hYM i, ← map_sub L]
    exact anticommutator_tensorLeftEnd ((bS i).sign_anticomm (by decide)) (hS.d_ξ i)
  have hdf : ∀ i, d * f i + f i * d = Y i - Z i := fun i => by
    rw [← map_sub R, ← map_sub rL]
    exact anticommutator_tensorRightEnd (anticommutator_tensorLeftEnd
      ((bT (σ i)).sign_anticomm (by decide)) (hT.d_ξ (σ i)))
  have hdg : ∀ i, d * g i + g i * d = Z i - W i := fun i => by
    rw [show Z i = R (rR (xP (τ (σ i)))) from congrArg R (Subtype.ext
      (tensor_ext N P fun m p => xr_tmul N P (τ (σ i)) m p)), ← map_sub R, ← map_sub rR]
    exact anticommutator_tensorRightEnd (anticommutator_tensorRightEnd (hU.d_ξ (τ (σ i))))
  refine ⟨∑ i, hFour l (X i) (Y i) (Z i) (W i) * (e i * f i * g i), ?_, ?_, ?_⟩
  · refine sum_mem fun i _ => ⟨mem_leftCentralizer.mpr fun j => ?_,
      mem_rightCentralizer.mpr fun j => ?_⟩
    · rw [← hxl j]
      have hX : Commute (X i) (L (xM j)) :=
        (show Commute (xM i) (xM j) from Subtype.ext (M.xl_comm i j)).map L
      refine (((commute_hFour hX.symm (hLR _ _) (hLR _ _) (hLR _ _) l).symm).mul_left
        (((show Commute (e i) (L (xM j)) from
          (show Commute (xi i) (xM j) from Subtype.ext (hS.x_ξ j i).eq.symm).map L).mul_left
        ?_).mul_left ?_))
      · exact ((show Commute sM (xM j) from Subtype.ext (M.sign_comp_xl j)).map L).mul_left
          (hLR _ _).symm
      · exact ((show Commute sM (xM j) from Subtype.ext (M.sign_comp_xl j)).map L).mul_left
          (hLR _ _).symm
    · rw [← hxr j]
      refine (((commute_hFour (hLR _ _).symm ?_ ?_ ?_ l).symm).mul_left
        (((show Commute (e i) (R (rR (yP j))) from hLR _ _).mul_left ?_).mul_left ?_))
      · exact (show Commute (rR (yP j)) (rL (xN (σ i))) from
          Subtype.ext (tensor_ext N P fun _ _ => rfl)).map R
      · exact (show Commute (rR (yP j)) (rL (yN (τ (σ i)))) from
          Subtype.ext (tensor_ext N P fun _ _ => rfl)).map R
      · exact (((show Commute (yP j) (yP (ρ (τ (σ i)))) from
          Subtype.ext (P.xr_comm _ _)).map rR).map R)
      · exact (sR _).mul_left ((hηW _ _).map R)
      · refine (sR _).mul_left (Commute.map (Commute.mul_left ?_ ?_) R)
        · exact Subtype.ext (tensor_ext N P fun _ _ => rfl)
        · exact (show Commute (ze (τ (σ i))) (yP j) from Subtype.ext (hU.y_ξ j _).eq.symm).map rR
  · refine hasBidegree_sum fun i _ => ((hasBidegree_hFour
      (hasBidegree_tensorLeftEnd (hasBidegree_xl i))
      (hasBidegree_tensorRightEnd (hasBidegree_tensorLeftEnd (hasBidegree_xl _)))
      (hasBidegree_tensorRightEnd (hasBidegree_tensorLeftEnd (hasBidegree_xr _)))
      (hasBidegree_tensorRightEnd (hasBidegree_tensorRightEnd (hasBidegree_xr _))) l).mul
      (((hasBidegree_tensorLeftEnd (bS i)).mul
        ((hasBidegree_tensorSign M (N.tensor P)).mul
          (hasBidegree_tensorRightEnd (hasBidegree_tensorLeftEnd (bT (σ i)))))).mul
        ((hasBidegree_tensorSign M (N.tensor P)).mul (hasBidegree_tensorRightEnd
          ((hasBidegree_tensorSign N P).mul
            (hasBidegree_tensorRightEnd (bU (τ (σ i))))))))).of_eq (by ring) (by ring)
  · rw [hl, hr, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Eq.trans ?_ (Finset.sum_congr rfl fun i _ => hThree_sub_eq_boundary_hFour (hXY i)
      (hXZ i) (hXW i) (hYZ i) (hYW i) (hZW i) (hdX i) (hdY i) (hdZ i) (hdW i) (heY i) (hLR _ _)
      (hLR _ _) (hfZ i) (hfW i) (hde i) (hdf i) (hdg i) l)
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    abel

end Associator

end FurtherTheory
