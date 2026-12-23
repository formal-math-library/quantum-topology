import Canon.Lemmas.FurtherTheory.KRSSInvariance.LastVariable

/-!
# Cocycles of a crossing with the last variable

Let `U` be a complex over `n + 1` variables and `Q` one over `n`, with bimodule maps
`f : U → Q[y]` and `g : Q[y] → U` such that `f` is surjective, the elements killed by `f` are
values of `θ_y`, those killed by `θ_y` are values of `g`, and `f g` is multiplication by `y - A`
for an endomorphism `A` of `Q`: this is the middle term of the complex of a crossing of the last
strand with an old one. Here are the two facts on cocycles in the variables outside a block that
compute the homology of the crossing.

## Main results

* `FurtherTheory.IsLastCrossing.exists_lift`: every cocycle of `Q[y]` is the image of the last
  part of one of `U`.
* `FurtherTheory.IsLastCrossing.exists_koszulOn_eq`: a cocycle of `U` whose image is a constant
  up to coboundaries is a coboundary, and so is the constant.
-/

noncomputable section

namespace FurtherTheory

open Soergel Soergel.BimoduleComplex KnotsQuivers

variable {k : Type} [CommRing k] {n : ℕ}

/-- In `M[y]` the new variable acts alike from both sides. -/
theorem extend_theta_last_apply (M : BimoduleComplex k n) (u : M.extend.carrier) :
    M.extend.theta (Fin.last n) u = 0 :=
  LinearMap.congr_fun (sub_eq_zero.mpr M.extend_xl_last_eq_xr_last) u

/-- An old variable acts on `M[y]` through the coefficients. -/
theorem extend_theta_castSucc_apply (M : BimoduleComplex k n) (p : Fin n) (u : M.extend.carrier) :
    M.extend.theta p.castSucc u = Finsupp.mapRange.linearMap (M.theta p) u := by
  rw [theta_apply, extend_xl_castSucc, extend_xr_castSucc]
  exact Finsupp.ext fun _ => rfl

/-- The constant polynomials. -/
abbrev constVar (Q : BimoduleComplex k n) : Q.carrier →ₗ[k] Q.extend.carrier :=
  Finsupp.lsingle 0

/-- The data of the middle term of a crossing of the last strand with an old one. -/
structure IsLastCrossing (U : BimoduleComplex k (n + 1)) (Q : BimoduleComplex k n)
    (f : U.carrier →ₗ[k] Q.extend.carrier) (g : Q.extend.carrier →ₗ[k] U.carrier)
    (A : Module.End k Q.carrier) : Prop where
  f_mem : f ∈ biHom U Q.extend
  g_mem : g ∈ biHom Q.extend U
  A_mem : A ∈ Q.biCentralizer
  A_piece : ∀ a b v, v ∈ Q.piece a b → A v ∈ Q.piece (a + 2) b
  A_d : ∀ v, A (Q.d v) = Q.d (A v)
  surjective_f : Function.Surjective f
  exists_theta_eq : ∀ u, f u = 0 → ∃ c, U.theta (Fin.last n) c = u
  exists_g_eq : ∀ u, U.theta (Fin.last n) u = 0 → ∃ z, g z = u
  f_g : ∀ z : ℕ →₀ Q.carrier,
    f (g z) = mulVar (k := k) Q.carrier z - Finsupp.mapRange.linearMap A z

namespace IsLastCrossing

variable {U : BimoduleComplex k (n + 1)} {Q : BimoduleComplex k n}
  {f : U.carrier →ₗ[k] Q.extend.carrier} {g : Q.extend.carrier →ₗ[k] U.carrier}
  {A : Module.End k Q.carrier} (h : IsLastCrossing U Q f g A)

include h

/-- `f` kills the operator of the last variable. -/
theorem f_theta_last (u : U.carrier) : f (U.theta (Fin.last n) u) = 0 :=
  (biHom_theta h.f_mem _ u).trans (extend_theta_last_apply Q _)

/-- The operator of the last variable kills the values of `g`. -/
theorem theta_last_g (z : Q.extend.carrier) : U.theta (Fin.last n) (g z) = 0 := by
  rw [← biHom_theta h.g_mem, extend_theta_last_apply, map_zero]

/-- The values of `f g` vanish at `A`. -/
theorem evalVar_f_g (z : Q.extend.carrier) : evalVar A (f (g z)) = 0 := by
  have aux : ∀ v : ℕ →₀ Q.carrier,
      evalVar A (mulVar (k := k) Q.carrier v - Finsupp.mapRange.linearMap A v) = 0 := fun v => by
    rw [map_sub, evalVar_mulVar, evalVar_mapRange_self, sub_self]
  exact (congrArg (evalVar A) (h.f_g z)).trans (aux z)

/-- The divided difference at `A` is a left inverse of `f g`. -/
theorem divDiff_f_g (z : Q.extend.carrier) : divDiff A (f (g z)) = z := by
  have aux : ∀ v : ℕ →₀ Q.carrier,
      divDiff A (mulVar (k := k) Q.carrier v - Finsupp.mapRange.linearMap A v) = v := fun v => by
    rw [map_sub, divDiff_mulVar_sub]
  exact (congrArg (divDiff A) (h.f_g z)).trans (aux z)

/-- Every element of `Q[y]` is a constant plus a value of `f g`. -/
theorem f_g_divDiff (q : Q.extend.carrier) :
    f (g (divDiff A q)) + constVar Q (evalVar A q) = q :=
  Eq.trans (congrArg₂ (fun a b : ℕ →₀ Q.carrier => a + b)
    ((h.f_g _).trans (mulVar_divDiff_sub A q)) rfl)
    (sub_add_cancel (q : ℕ →₀ Q.carrier) _)

/-- `A` commutes with the operators of the variables. -/
theorem comm_A {n' : Fin n} (v : Q.carrier) : A (Q.theta n' v) = Q.theta n' (A v) :=
  biHom_theta (mem_biHom_of_mem_biCentralizer h.A_mem) n' v

end IsLastCrossing

variable (U : BimoduleComplex k (n + 1)) (Q : BimoduleComplex k n)

/-- A map of bimodules is one over the old variables. -/
theorem biHom_restrict {M N : BimoduleComplex k (n + 1)} {f : M.carrier →ₗ[k] N.carrier}
    (hf : f ∈ biHom M N) : f ∈ biHom M.restrict N.restrict :=
  ⟨fun i => hf.1 i.castSucc, fun i => hf.2 i.castSucc⟩

/-- Evaluation at `A` is a map of bimodules over the old variables. -/
theorem evalVar_mem_biHom {A : Module.End k Q.carrier} (hA : A ∈ Q.biCentralizer) :
    evalVar A ∈ biHom Q.extend.restrict Q := by
  have hA' := mem_biHom_of_mem_biCentralizer hA
  constructor <;> intro p u
  · show evalVar A (Q.extend.xl p.castSucc u) = _
    rw [extend_xl_castSucc]
    exact evalVar_mapRange (fun v => (hA'.1 p v).symm) u
  · show evalVar A (Q.extend.xr p.castSucc u) = _
    rw [extend_xr_castSucc]
    exact evalVar_mapRange (fun v => (hA'.2 p v).symm) u

/-- The divided difference at `A` is a map of bimodules over the old variables. -/
theorem divDiff_mem_biHom {A : Module.End k Q.carrier} (hA : A ∈ Q.biCentralizer) :
    divDiff A ∈ biHom Q.extend.restrict Q.extend.restrict := by
  have hA' := mem_biHom_of_mem_biCentralizer hA
  constructor <;> intro p u
  · show divDiff A (Q.extend.xl p.castSucc u) = Q.extend.xl p.castSucc (divDiff A u)
    rw [extend_xl_castSucc]
    exact divDiff_mapRange (fun v => (hA'.1 p v).symm) u
  · show divDiff A (Q.extend.xr p.castSucc u) = Q.extend.xr p.castSucc (divDiff A u)
    rw [extend_xr_castSucc]
    exact divDiff_mapRange (fun v => (hA'.2 p v).symm) u

/-- The constants are a map of bimodules over the old variables. -/
theorem single_zero_mem_biHom :
    (Finsupp.lsingle 0 : Q.carrier →ₗ[k] ℕ →₀ Q.carrier) ∈ biHom Q Q.extend.restrict := by
  constructor <;> intro p u
  · show Finsupp.single 0 (Q.xl p u) = Q.extend.xl p.castSucc (Finsupp.single 0 u)
    exact single_zero_extend_xl Q p u
  · show Finsupp.single 0 (Q.xr p u) = Q.extend.xr p.castSucc (Finsupp.single 0 u)
    exact single_zero_extend_xr Q p u

variable {r : ℕ}

/-- The Koszul differential in the old variables outside the block. -/
abbrev oldD (r : ℕ) (M : BimoduleComplex k n) :
    Module.End k (M.KoszulCochains (outsideBlock n r)) :=
  M.koszulOn (outsideBlock n r)

/-- A linear map on cochains in the old variables outside the block. -/
abbrev mapC (r : ℕ) (M N : BimoduleComplex k n) (f : M.carrier →ₗ[k] N.carrier) :
    M.KoszulCochains (outsideBlock n r) →ₗ[k] N.KoszulCochains (outsideBlock n r) :=
  componentwiseHom (outsideBlock n r) M N f

/-- The sign of the number of old variables commutes with maps of the values. -/
theorem signParts_componentwiseHom {M N : BimoduleComplex k (n + 1)}
    (f : M.carrier →ₗ[k] N.carrier) (φ : M.restrict.KoszulCochains (outsideBlock n r)) :
    componentwiseHom (outsideBlock n r) M.restrict N.restrict f (signParts M φ) =
      signParts N (componentwiseHom (outsideBlock n r) M.restrict N.restrict f φ) :=
  funext fun _ => map_zsmul f _ _

namespace IsLastCrossing

variable {U Q} {f : U.carrier →ₗ[k] Q.extend.carrier} {g : Q.extend.carrier →ₗ[k] U.carrier}
  {A : Module.End k Q.carrier} (h : IsLastCrossing U Q f g A) (hr : r ≤ n)

include h in
/-- **Lifting.** Every cocycle of `Q[y]` in the old variables is the image of the last part of a
cocycle of `U`. -/
theorem exists_lift (q : Q.extend.restrict.KoszulCochains (outsideBlock n r))
    (hq : (oldD r Q.extend.restrict) q = 0) :
    ∃ φ : U.KoszulCochains (outsideBlock (n + 1) r), U.koszulOn _ φ = 0 ∧
      mapC r U.restrict Q.extend.restrict f (lastPart U hr φ) = q := by
  let F := mapC r U.restrict Q.extend.restrict f
  let G := mapC r Q.extend.restrict U.restrict g
  let D := mapC r Q.extend.restrict Q.extend.restrict (divDiff A)
  let Θ := lastTheta (r := r) U
  choose cval hcval using fun J => h.surjective_f (q J)
  let c : U.restrict.KoszulCochains (outsideBlock n r) := cval
  have hc : F c = q := funext hcval
  have hfc : F ((oldD r U.restrict) c) = 0 :=
    (componentwiseHom_koszulOn _ (biHom_restrict h.f_mem) c).trans ((congrArg _ hc).trans hq)
  choose c₀val hc₀val using fun J => h.exists_theta_eq _ (congrFun hfc J)
  let c₀ : U.restrict.KoszulCochains (outsideBlock n r) := c₀val
  have hc₀ : Θ c₀ = (oldD r U.restrict) c := funext hc₀val
  have hΘc₀ : Θ ((oldD r U.restrict) c₀) = 0 :=
    (lastTheta_koszulOn U c₀).trans ((congrArg _ hc₀).trans
        (LinearMap.congr_fun (U.restrict.koszulOn_mul_self _) c))
  choose zval hzval using fun J => h.exists_g_eq _ (congrFun hΘc₀ J)
  let z : Q.extend.restrict.KoszulCochains (outsideBlock n r) := zval
  have hz : G z = (oldD r U.restrict) c₀ := funext hzval
  have hz' : (oldD r Q.extend.restrict) (D (F c₀)) = z := by
    rw [← componentwiseHom_koszulOn _ (divDiff_mem_biHom Q h.A_mem),
      ← componentwiseHom_koszulOn _ (biHom_restrict h.f_mem), ← hz]
    exact funext fun J => h.divDiff_f_g (z J)
  let c₁ := c₀ - G (D (F c₀))
  have hc₁ : (oldD r U.restrict) c₁ = 0 := by
    rw [map_sub, ← componentwiseHom_koszulOn _ (biHom_restrict h.g_mem), hz']
    exact sub_eq_zero.mpr hz.symm
  have hΘc₁ : Θ c₁ = (oldD r U.restrict) c := by
    rw [← hc₀, map_sub, sub_eq_self]
    exact funext fun J => h.theta_last_g _
  refine ⟨joinParts U (-signParts U c₁) c, (koszulOn_eq_zero_iff U hr _).mpr ⟨?_, ?_⟩, ?_⟩
  · rw [restPart_joinParts, map_neg, show (oldD r U.restrict) (signParts U c₁) =
        -signParts U ((oldD r U.restrict) c₁) by
      rw [signParts_koszulOn, neg_neg], hc₁, map_zero,
      neg_zero, neg_zero]
  · rw [restPart_joinParts, lastPart_joinParts, map_neg, map_neg, ← signParts_lastTheta,
      signParts_signParts, ← sub_eq_add_neg, sub_eq_zero]
    exact hΘc₁.symm
  · rw [lastPart_joinParts]
    exact hc

include h in
/-- A cocycle of `U` whose image is a constant up to coboundaries is a coboundary, and so is the
constant. -/
theorem exists_koszulOn_eq (φ : U.KoszulCochains (outsideBlock (n + 1) r))
    (hφ : U.koszulOn _ φ = 0) (v : Q.KoszulCochains (outsideBlock n r))
    (a b : Q.extend.restrict.KoszulCochains (outsideBlock n r))
    (hlast : mapC r U.restrict Q.extend.restrict f (lastPart U hr φ) =
      (oldD r Q.extend.restrict) b)
    (hrest : mapC r U.restrict Q.extend.restrict f (restPart U r φ) =
      mapC r Q Q.extend.restrict (constVar Q) v + (oldD r Q.extend.restrict) a) :
    (∃ ψ, U.koszulOn _ ψ = φ) ∧ ∃ w, (oldD r Q) w = v := by
  let F := mapC r U.restrict Q.extend.restrict f
  let G := mapC r Q.extend.restrict U.restrict g
  let D := mapC r Q.extend.restrict Q.extend.restrict (divDiff A)
  let E := mapC r Q.extend.restrict Q (evalVar A)
  let C := mapC r Q Q.extend.restrict (constVar Q)
  let Θ := lastTheta (r := r) U
  have hΘD : ∀ χ, Θ ((oldD r U.restrict) χ) = (oldD r U.restrict) (Θ χ) :=
    lastTheta_koszulOn U
  have hFD : ∀ χ, F ((oldD r U.restrict) χ) = (oldD r Q.extend.restrict) (F χ) :=
    componentwiseHom_koszulOn _ (biHom_restrict h.f_mem)
  have hGD : ∀ χ, G ((oldD r Q.extend.restrict) χ) = (oldD r U.restrict) (G χ) :=
    componentwiseHom_koszulOn _ (biHom_restrict h.g_mem)
  have hΘG : ∀ χ, Θ (G χ) = 0 := fun χ => funext fun J => h.theta_last_g (χ J)
  choose a'val ha'val using fun J => h.surjective_f (a J)
  let a' : U.restrict.KoszulCochains (outsideBlock n r) := a'val
  choose b'val hb'val using fun J => h.surjective_f (b J)
  let b' : U.restrict.KoszulCochains (outsideBlock n r) := b'val
  have ha' : F a' = a := funext ha'val
  have hb' : F b' = b := funext hb'val
  let φ₁ := φ - U.koszulOn _ (joinParts U a' b')
  have hφ₁ : U.koszulOn _ φ₁ = 0 := by
    rw [map_sub, hφ, ← Module.End.mul_apply, koszulOn_mul_self, LinearMap.zero_apply, sub_zero]
  have hrest₁ : F (restPart U r φ₁) = C v := by
    rw [map_sub, restPart_koszulOn U hr, restPart_joinParts, map_sub, hFD, ha']
    exact sub_eq_iff_eq_add.mpr hrest
  have hlast₁ : F (lastPart U hr φ₁) = 0 := by
    rw [map_sub, lastPart_koszulOn, lastPart_joinParts, restPart_joinParts, map_sub, map_add,
      hFD, hb', signParts_componentwiseHom]
    have hF : F (Θ a') = 0 := funext fun J => h.f_theta_last (a' J)
    rw [hF, map_zero, add_zero]
    exact sub_eq_zero.mpr hlast
  choose cval hcval using fun J => h.exists_theta_eq _ (congrFun hlast₁ J)
  let c : U.restrict.KoszulCochains (outsideBlock n r) := cval
  have hc : Θ c = lastPart U hr φ₁ := funext hcval
  obtain ⟨hr₁, hl₁⟩ := (koszulOn_eq_zero_iff U hr φ₁).mp hφ₁
  have hker : Θ ((oldD r U.restrict) c + signParts U (restPart U r φ₁)) = 0 := by
    rw [map_add, hΘD, hc]
    rw [signParts_lastTheta] at hl₁
    exact hl₁
  choose zval hzval using fun J => h.exists_g_eq _ (congrFun hker J)
  let z : Q.extend.restrict.KoszulCochains (outsideBlock n r) := zval
  have hz : G z = (oldD r U.restrict) c + signParts U (restPart U r φ₁) := funext hzval
  let φ₂ := φ₁ - U.koszulOn _ (joinParts U (signParts U c) 0)
  have hrest₂ : restPart U r φ₂ = G (signParts Q.extend z) := by
    rw [map_sub, restPart_koszulOn U hr, restPart_joinParts, signParts_componentwiseHom, hz,
      map_add, signParts_signParts, signParts_koszulOn]
    abel
  have hlast₂ : lastPart U hr φ₂ = 0 := by
    rw [map_sub, lastPart_koszulOn, lastPart_joinParts, restPart_joinParts, map_zero, zero_add,
      ← signParts_lastTheta, signParts_signParts, hc, sub_self]
  let z' := signParts Q.extend z
  let a'' := F (signParts U c)
  have hFz : F (G z') = C v - (oldD r Q.extend.restrict) a'' := by
    rw [← hrest₂, map_sub, map_sub, hrest₁, restPart_koszulOn U hr, restPart_joinParts, hFD]
  have hv : (oldD r Q) (E a'') = v := by
    have h₀ := congrArg E hFz
    rw [map_sub, componentwiseHom_koszulOn _ (evalVar_mem_biHom Q h.A_mem)] at h₀
    have h₁ : E (F (G z')) = 0 := funext fun J => h.evalVar_f_g (z' J)
    have h₂ : E (C v) = v := funext fun J => evalVar_single_zero A (v J)
    rw [h₁, h₂] at h₀
    exact (sub_eq_zero.mp h₀.symm).symm
  have hz' : z' = -(oldD r Q.extend.restrict) (D a'') := by
    have h₀ := congrArg D hFz
    rw [map_sub, componentwiseHom_koszulOn _ (divDiff_mem_biHom Q h.A_mem)] at h₀
    have h₁ : D (F (G z')) = z' := funext fun J => h.divDiff_f_g (z' J)
    have h₂ : D (C v) = 0 := funext fun J => divDiff_single_zero A (v J)
    rwa [h₁, h₂, zero_sub] at h₀
  refine ⟨⟨joinParts U a' b' + joinParts U (signParts U c) 0 +
    joinParts U (-G (D a'')) 0, ?_⟩, _, hv⟩
  have hφ₂ : U.koszulOn _ (joinParts U (-G (D a'')) 0) = φ₂ := by
    refine ext_parts U hr ?_ ?_
    · rw [restPart_koszulOn U hr, restPart_joinParts, hrest₂, map_neg, ← hGD, ← map_neg]
      exact congrArg G hz'.symm
    · rw [lastPart_koszulOn, lastPart_joinParts, restPart_joinParts, map_zero, zero_add, hlast₂,
        map_neg, hΘG, neg_zero, map_zero]
  rw [map_add, map_add, hφ₂]
  simp only [φ₂, φ₁]
  abel

/-- A linear map on cochains in all the variables outside the block. -/
abbrev mapS (r : ℕ) (M N : BimoduleComplex k (n + 1)) (f : M.carrier →ₗ[k] N.carrier) :
    M.KoszulCochains (outsideBlock (n + 1) r) →ₗ[k] N.KoszulCochains (outsideBlock (n + 1) r) :=
  componentwiseHom (outsideBlock (n + 1) r) M N f

/-- Taking the part without the last variable commutes with maps of the values. -/
theorem restPart_mapS {M N : BimoduleComplex k (n + 1)} (f : M.carrier →ₗ[k] N.carrier)
    (φ : M.KoszulCochains (outsideBlock (n + 1) r)) :
    restPart N r (mapS r M N f φ) = mapC r M.restrict N.restrict f (restPart M r φ) :=
  rfl

/-- Taking the part with the last variable commutes with maps of the values. -/
theorem lastPart_mapS {M N : BimoduleComplex k (n + 1)} (f : M.carrier →ₗ[k] N.carrier)
    (φ : M.KoszulCochains (outsideBlock (n + 1) r)) :
    lastPart N hr (mapS r M N f φ) = mapC r M.restrict N.restrict f (lastPart M hr φ) :=
  rfl

include h hr in
/-- An image of a cocycle that is a constant up to a coboundary comes from a coboundary. -/
theorem exists_eq_of_add_const (φ : U.KoszulCochains (outsideBlock (n + 1) r))
    (hφ : U.koszulOn _ φ = 0) (v : Q.KoszulCochains (outsideBlock n r))
    (ψ : Q.extend.KoszulCochains (outsideBlock (n + 1) r))
    (hψ : Q.extend.koszulOn _ ψ = mapS r U Q.extend f φ +
      joinParts Q.extend (mapC r Q Q.extend.restrict (constVar Q) v) 0) :
    (∃ χ, U.koszulOn _ χ = φ) ∧ ∃ w, oldD r Q w = v := by
  have hrest := congrArg (restPart Q.extend r) hψ
  have hlast := congrArg (lastPart Q.extend hr) hψ
  rw [map_add, restPart_koszulOn Q.extend hr, restPart_joinParts, restPart_mapS] at hrest
  rw [map_add, lastPart_koszulOn, lastPart_joinParts, lastPart_mapS, add_zero] at hlast
  have h0 : lastTheta Q.extend (restPart Q.extend r ψ) = 0 :=
    funext fun J => extend_theta_last_apply Q _
  rw [h0, map_zero, add_zero] at hlast
  obtain ⟨hx, w, hw⟩ := h.exists_koszulOn_eq hr φ hφ (-v) _ _ hlast.symm
    (by rw [map_neg, neg_add_eq_sub]; exact eq_sub_of_add_eq hrest.symm)
  exact ⟨hx, -w, by rw [map_neg, hw, neg_neg]⟩

include h hr in
/-- Every cocycle of `Q[y]` is the image of one of `U` plus a constant one. -/
theorem exists_add_const (y : Q.extend.KoszulCochains (outsideBlock (n + 1) r))
    (hy : Q.extend.koszulOn _ y = 0) :
    ∃ φ, U.koszulOn _ φ = 0 ∧ ∃ v, oldD r Q v = 0 ∧ mapS r U Q.extend f φ +
      joinParts Q.extend (mapC r Q Q.extend.restrict (constVar Q) v) 0 = y := by
  obtain ⟨hy₀, hy₁⟩ := (koszulOn_eq_zero_iff Q.extend hr y).mp hy
  have h0 : lastTheta Q.extend (restPart Q.extend r y) = 0 :=
    funext fun J => extend_theta_last_apply Q _
  rw [h0, map_zero, add_zero] at hy₁
  obtain ⟨φ₀, hφ₀, hl₀⟩ := h.exists_lift hr (lastPart Q.extend hr y) hy₁
  obtain ⟨hr₀, -⟩ := (koszulOn_eq_zero_iff U hr φ₀).mp hφ₀
  let F := mapC r U.restrict Q.extend.restrict f
  let G := mapC r Q.extend.restrict U.restrict g
  let DD := mapC r Q.extend.restrict Q.extend.restrict (divDiff A)
  let rr := restPart Q.extend r y - F (restPart U r φ₀)
  have hrr : oldD r Q.extend.restrict rr = 0 := by
    rw [map_sub, ← componentwiseHom_koszulOn _ (biHom_restrict h.f_mem), hr₀, map_zero, sub_zero]
    exact hy₀
  refine ⟨φ₀ + joinParts U (G (DD rr)) 0, ?_, mapC r Q.extend.restrict Q (evalVar A) rr, ?_, ?_⟩
  · rw [map_add, hφ₀, zero_add, koszulOn_eq_zero_iff U hr, restPart_joinParts,
      lastPart_joinParts, map_zero, zero_add]
    constructor
    · rw [← componentwiseHom_koszulOn _ (biHom_restrict h.g_mem),
        ← componentwiseHom_koszulOn _ (divDiff_mem_biHom Q h.A_mem), hrr, map_zero, map_zero]
    · refine (congrArg _ ?_).trans (map_zero _)
      exact funext fun J => h.theta_last_g _
  · rw [← componentwiseHom_koszulOn _ (evalVar_mem_biHom Q h.A_mem), hrr, map_zero]
  · refine ext_parts Q.extend hr ?_ ?_
    · rw [map_add, restPart_joinParts, restPart_mapS, map_add, restPart_joinParts, map_add,
        add_assoc]
      refine (congrArg (F (restPart U r φ₀) + ·) ?_).trans (add_sub_cancel _ _)
      exact funext fun J => h.f_g_divDiff (rr J)
    · rw [map_add, lastPart_joinParts, lastPart_mapS, map_add, lastPart_joinParts, add_zero,
        add_zero]
      exact hl₀

include h in
/-- A cocycle of `U` with trivial divided differences and last values is a coboundary. -/
theorem exists_eq_of_divDiff (y : U.KoszulCochains (outsideBlock (n + 1) r))
    (hy : U.koszulOn _ y = 0) (ψ : Q.extend.KoszulCochains (outsideBlock (n + 1) r))
    (hrest : mapC r Q.extend.restrict Q.extend.restrict (divDiff A)
      (mapC r U.restrict Q.extend.restrict f (restPart U r y)) =
        oldD r Q.extend.restrict (restPart Q.extend r ψ))
    (hlast : mapC r Q.extend.restrict Q.extend.restrict (divDiff A)
      (mapC r U.restrict Q.extend.restrict f (lastPart U hr y)) =
        oldD r Q.extend.restrict (lastPart Q.extend hr ψ))
    (w : Q.KoszulCochains (outsideBlock n r))
    (hw : oldD r Q w = mapC r Q.extend.restrict Q (evalVar A)
      (mapC r U.restrict Q.extend.restrict f (lastPart U hr y))) :
    ∃ χ, U.koszulOn _ χ = y := by
  let F := mapC r U.restrict Q.extend.restrict f
  let G := mapC r Q.extend.restrict U.restrict g
  let C := mapC r Q Q.extend.restrict (constVar Q)
  let E := mapC r Q.extend.restrict Q (evalVar A)
  have hFD := componentwiseHom_koszulOn (outsideBlock n r) (biHom_restrict h.f_mem)
  have hGD := componentwiseHom_koszulOn (outsideBlock n r) (biHom_restrict h.g_mem)
  have hCD := componentwiseHom_koszulOn (outsideBlock n r) (single_zero_mem_biHom Q)
  refine (h.exists_koszulOn_eq hr y hy (E (F (restPart U r y)))
    (F (G (restPart Q.extend r ψ))) (F (G (lastPart Q.extend hr ψ)) + C w) ?_ ?_).1
  · rw [map_add, ← hFD, ← hGD, ← hCD, hw, ← hlast]
    exact (funext fun J => h.f_g_divDiff _).symm
  · rw [← hFD, ← hGD, ← hrest]
    exact (funext fun J => (h.f_g_divDiff _).symm.trans (add_comm _ _))

end IsLastCrossing

end FurtherTheory
