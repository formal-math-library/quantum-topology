import Canon.Algebra.PDG.Triangle
import Canon.Lemmas.PDG.Derived.ConeHomotopy
import Canon.Lemmas.PDG.Derived.Fractions
import Canon.Lemmas.PDG.Derived.SuspensionSquare

/-!
# Morphisms, completion and rotation of standard triangles

A square of p-DG modules that commutes up to homotopy gives a morphism of standard triangles
(`FurtherTheory.PDGTriangle.exists_coneMap`), every morphism of the derived category is the first
map of an exact triangle (`FurtherTheory.PDGTriangle.exists_isExactTriple_first`), and the cone of
the inclusion into a cone is the suspension, the third map of the rotated triangle being the
negative of the suspended first one (`FurtherTheory.PDGTriangle.isExactTriple_rotate`).
-/

noncomputable section

open CategoryTheory Finset PDG

namespace FurtherTheory.PDGTriangle

universe u

variable {k : Type u} [CommRing k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A : Alg k p δ}
  {M N M' N' : Mod A}

omit [Fact p.Prime] [CharP k p] in
/-- The image in the derived category of a composite. -/
theorem toDerivedMap_comp {P : Mod A} (f : M ⟶ N) (g : N ⟶ P) :
    toDerivedMap (f ≫ g) = toDerivedMap f ≫ toDerivedMap g := by
  rw [toDerivedMap, Functor.map_comp]
  exact (derivedQ A).map_comp _ _

omit [Fact p.Prime] [CharP k p] in
/-- The image in the derived category of an identity. -/
theorem toDerivedMap_id (M : Mod A) : toDerivedMap (𝟙 M) = 𝟙 (toDerived M) := by
  rw [toDerivedMap, CategoryTheory.Functor.map_id]
  exact (derivedQ A).map_id _

/-- The suspension in the derived category of the image of a morphism. -/
theorem suspension_map_toDerivedMap (f : M ⟶ N) :
    (DerivedCategory.suspension A).map (toDerivedMap f) =
      toDerivedMap (Mod.suspensionMap f) :=
  rfl

omit [Fact p.Prime] [CharP k p] in
/-- The image in the derived category of a quasi-isomorphism is invertible. -/
theorem isIso_toDerivedMap {f : M ⟶ N} (h : IsQuasiIso f) : IsIso (toDerivedMap f) :=
  Localization.inverts (derivedQ A) (quasiIso A) _ ⟨f, h, rfl⟩

/-- A square that commutes up to homotopy gives a morphism of cones that commutes with the
inclusions and with the projections. -/
theorem exists_coneMap {u : M ⟶ N} {u' : M' ⟶ N'} (a : M ⟶ M') (b : N ⟶ N')
    (h : (toHomotopy A).map (u ≫ b) = (toHomotopy A).map (a ≫ u')) :
    ∃ c : Mod.cone u ⟶ Mod.cone u', Mod.coneIncl u ≫ c = b ≫ Mod.coneIncl u' ∧
      c ≫ Mod.coneProj u' = Mod.coneProj u ≫ Mod.suspensionMap a := by
  obtain ⟨H, hH, hHe⟩ := (functor_map_eq_iff _ _).1 h
  let first : (N.carrier × (Fin (p - 1) → M.carrier)) →ₗ[A.carrier] N'.carrier :=
    b.toLinearMap.comp (LinearMap.fst A.carrier N.carrier (Fin (p - 1) → M.carrier)) +
      (Mod.coneSum H).comp (LinearMap.snd A.carrier N.carrier (Fin (p - 1) → M.carrier))
  let second := (a.toLinearMap.compLeft (Fin (p - 1))).comp
    (LinearMap.snd A.carrier N.carrier (Fin (p - 1) → M.carrier))
  refine ⟨{
      toLinearMap := first.prod second
      map_mem := fun e x hx => Submodule.mem_prod.2
        ⟨add_mem (b.map_mem e _ (Submodule.mem_prod.1 hx).1) (Mod.coneSum_mem hH u e hx),
          Submodule.mem_pi.2 fun i hi =>
            a.map_mem _ _ (Submodule.mem_pi.1 (Submodule.mem_prod.1 hx).2 i hi)⟩
      map_d := fun x => ?_ }, Mod.hom_ext fun n => ?_, Mod.hom_ext fun x => ?_⟩
  · refine Prod.ext ?_ (funext fun i => ?_)
    · change b.toLinearMap ((Mod.cone u).d x).1 + Mod.coneSum H ((Mod.cone u).d x).2 =
        N'.d (b.toLinearMap x.1 + Mod.coneSum H x.2) +
          ∑ i : Fin (p - 1), if i.val + 1 = p - 1 then u'.toLinearMap (a.toLinearMap (x.2 i)) else 0
      rw [map_add, Mod.d_coneSum u H x, Mod.cone_d_fst, map_add, b.map_d, map_sum]
      have hs : ∀ i : Fin (p - 1),
          b.toLinearMap (if i.val + 1 = p - 1 then u.toLinearMap (x.2 i) else 0) =
            (if i.val + 1 = p - 1 then Mod.commA^[p - 1] H (x.2 i) else 0) +
              if i.val + 1 = p - 1 then u'.toLinearMap (a.toLinearMap (x.2 i)) else 0 :=
        fun i => by
          split_ifs
          · refine eq_add_of_sub_eq ?_
            exact (hHe (x.2 i)).trans (Mod.homotopySum_eq_commA H (x.2 i))
          · simp
      simp only [hs, sum_add_distrib]
      abel
    · change a.toLinearMap (M.d (x.2 i) + if _ : (i : ℕ) = 0 then 0 else x.2 ⟨i - 1, by omega⟩) =
        M'.d (a.toLinearMap (x.2 i)) +
          if _ : (i : ℕ) = 0 then 0 else a.toLinearMap (x.2 ⟨i - 1, by omega⟩)
      rw [map_add, a.map_d]
      split_ifs <;> simp
  · refine Prod.ext ?_ (funext fun i => ?_)
    · exact (congrArg (b.toLinearMap n + ·) (map_zero (Mod.coneSum H))).trans (add_zero _)
    · exact map_zero a.toLinearMap
  · exact Prod.ext (Subsingleton.elim (α := (Mod.zero A).carrier) _ _) rfl

/-- Every morphism of the derived category is the first map of an exact triangle. -/
theorem exists_isExactTriple_first {X Y : DerivedCategory A} (φ : X ⟶ Y) :
    ∃ (Z : DerivedCategory A) (g : Y ⟶ Z) (h : Z ⟶ (DerivedCategory.suspension A).obj X),
      IsExactTriple φ g h := by
  obtain ⟨X, rfl⟩ : ∃ M : Mod A, toDerived M = X := ⟨X.as.obj.as, rfl⟩
  obtain ⟨Y, rfl⟩ : ∃ M : Mod A, toDerived M = Y := ⟨Y.as.obj.as, rfl⟩
  obtain ⟨φ', hφ⟩ := Localization.exists_leftFraction (derivedQ A) (quasiIso A) φ
  obtain ⟨u, hu⟩ := (toHomotopy A).map_surjective φ'.f
  have hs : IsIso ((derivedQ A).map φ'.s) := Localization.inverts (derivedQ A) (quasiIso A) _ φ'.hs
  let b : toDerived Y ≅ toDerived φ'.Y'.as := @asIso _ _ _ _ ((derivedQ A).map φ'.s) hs
  refine ⟨toDerived (Mod.cone u), b.hom ≫ toDerivedMap (Mod.coneIncl u),
    toDerivedMap (Mod.coneProj u) ≫ (DerivedCategory.suspensionIso X).inv,
    X, φ'.Y'.as, u, Iso.refl _, b, Iso.refl _, ?_, by simp, by simp⟩
  rw [hφ, Iso.refl_hom, Category.id_comp]
  exact (φ'.map_comp_map_s (derivedQ A) _).trans (congrArg (derivedQ A).map hu.symm)

/-- The differential of the cone of the inclusion into a cone, on the copy of the target. -/
theorem cone_coneIncl_d_fst_fst (u : M ⟶ N) (y : (Mod.cone (Mod.coneIncl u)).carrier) :
    ((Mod.cone (Mod.coneIncl u)).d y).1.1 = N.d y.1.1 +
      (∑ i : Fin (p - 1), if i.val + 1 = p - 1 then u.toLinearMap (y.1.2 i) else 0) +
        ∑ i : Fin (p - 1), if i.val + 1 = p - 1 then y.2 i else 0 := by
  refine congrArg (N.d y.1.1 + (∑ i : Fin (p - 1),
    if i.val + 1 = p - 1 then u.toLinearMap (y.1.2 i) else 0) + ·) ?_
  refine (map_sum (LinearMap.fst k N.carrier (Fin (p - 1) → M.carrier)) _ _).trans
    (sum_congr rfl fun i _ => ?_)
  split_ifs <;> rfl

/-- The differential of the cone of the inclusion into a cone, on the components of the source. -/
theorem cone_coneIncl_d_fst_snd (u : M ⟶ N) (y : (Mod.cone (Mod.coneIncl u)).carrier)
    (i : Fin (p - 1)) :
    ((Mod.cone (Mod.coneIncl u)).d y).1.2 i =
      M.d (y.1.2 i) + if _ : (i : ℕ) = 0 then 0 else y.1.2 ⟨i - 1, by omega⟩ := by
  refine (congrArg ((M.d (y.1.2 i) + if _ : (i : ℕ) = 0 then 0 else y.1.2 ⟨i - 1, by omega⟩) + ·)
    ?_).trans (add_zero _)
  refine (map_sum ((LinearMap.proj i).comp
    (LinearMap.snd k N.carrier (Fin (p - 1) → M.carrier))) _ _).trans (sum_eq_zero fun l _ => ?_)
  split_ifs <;> rfl

/-- A standard triangle, rotated, is exact with the negative of the suspended first map as third
map. -/
theorem isExactTriple_rotate (u : M ⟶ N) :
    IsExactTriple (toDerivedMap (Mod.coneIncl u))
      (toDerivedMap (Mod.coneProj u) ≫ (DerivedCategory.suspensionIso M).inv)
      ((DerivedCategory.suspension A).map (toDerivedMap (-u))) := by
  let v := Mod.coneIncl u
  let qL : ((Mod.cone v).carrier) →ₗ[A.carrier] (Mod.suspension M).carrier :=
    (Mod.coneProj u).toLinearMap.comp (LinearMap.fst A.carrier (Mod.cone u).carrier
      (Fin (p - 1) → N.carrier))
  let q : Mod.cone v ⟶ Mod.suspension M :=
    { toLinearMap := qL
      map_mem := fun e x hx => (Mod.coneProj u).map_mem e _ (Submodule.mem_prod.1 hx).1
      map_d := fun x => by
        change (Mod.coneProj u).toLinearMap ((Mod.cone v).d x).1 = _
        rw [Mod.cone_d_fst, map_add, map_sum, (Mod.coneProj u).map_d]
        refine (congrArg ((Mod.suspension M).d ((Mod.coneProj u).toLinearMap x.1) + ·)
          (sum_eq_zero fun i _ => ?_)).trans (add_zero _)
        rw [apply_ite (Mod.coneProj u).toLinearMap, map_zero]
        split_ifs
        · exact Prod.ext (Subsingleton.elim (α := (Mod.zero A).carrier) _ _) rfl
        · rfl }
  let sL : (Mod.suspension M).carrier →ₗ[A.carrier] (Mod.cone v).carrier :=
    (((0 : (Mod.suspension M).carrier →ₗ[A.carrier] N.carrier).prod
      (LinearMap.snd A.carrier (Mod.zero A).carrier (Fin (p - 1) → M.carrier))).prod
      ((-u.toLinearMap.compLeft (Fin (p - 1))).comp
        (LinearMap.snd A.carrier (Mod.zero A).carrier (Fin (p - 1) → M.carrier))))
  let s : Mod.suspension M ⟶ Mod.cone v :=
    { toLinearMap := sL
      map_mem := fun e x hx => by
        have h2 := Submodule.mem_pi.1 (Submodule.mem_prod.1 hx).2
        exact Submodule.mem_prod.2 ⟨Submodule.mem_prod.2 ⟨zero_mem _, Submodule.mem_pi.2 h2⟩,
          Submodule.mem_pi.2 fun i hi => neg_mem (u.map_mem _ _ (h2 i hi))⟩
      map_d := fun x => by
        refine Prod.ext (Prod.ext ?_ (funext fun i => ?_)) (funext fun i => ?_)
        · refine Eq.trans ?_ (cone_coneIncl_d_fst_fst u (sL x)).symm
          change (0 : N.carrier) = N.d 0 +
            (∑ i : Fin (p - 1), if i.val + 1 = p - 1 then u.toLinearMap (x.2 i) else 0) +
              ∑ i : Fin (p - 1), if i.val + 1 = p - 1 then -u.toLinearMap (x.2 i) else 0
          rw [map_zero, zero_add, ← sum_add_distrib]
          refine (sum_eq_zero fun i _ => ?_).symm
          split_ifs <;> simp
        · exact (cone_coneIncl_d_fst_snd u (sL x) i).symm
        · change -u.toLinearMap (M.d (x.2 i) +
              if _ : (i : ℕ) = 0 then 0 else x.2 ⟨i - 1, by omega⟩) =
            N.d (-u.toLinearMap (x.2 i)) +
              if _ : (i : ℕ) = 0 then 0 else -u.toLinearMap (x.2 ⟨i - 1, by omega⟩)
          rw [map_add, u.map_d, map_neg, neg_add]
          split_ifs <;> simp }
  let πL : (Mod.cone v).carrier →ₗ[A.carrier] (Mod.cone (𝟙 N)).carrier :=
    ((LinearMap.fst A.carrier N.carrier (Fin (p - 1) → M.carrier)).comp
      (LinearMap.fst A.carrier (Mod.cone u).carrier (Fin (p - 1) → N.carrier))).prod
      (LinearMap.snd A.carrier (Mod.cone u).carrier (Fin (p - 1) → N.carrier) +
        (u.toLinearMap.compLeft (Fin (p - 1))).comp
          ((LinearMap.snd A.carrier N.carrier (Fin (p - 1) → M.carrier)).comp
            (LinearMap.fst A.carrier (Mod.cone u).carrier (Fin (p - 1) → N.carrier))))
  let π : Mod.cone v ⟶ Mod.cone (𝟙 N) :=
    { toLinearMap := πL
      map_mem := fun e x hx => by
        obtain ⟨h1, h2⟩ := Submodule.mem_prod.1 hx
        obtain ⟨h11, h12⟩ := Submodule.mem_prod.1 h1
        exact Submodule.mem_prod.2 ⟨h11, Submodule.mem_pi.2 fun i hi =>
          add_mem (Submodule.mem_pi.1 h2 i hi) (u.map_mem _ _ (Submodule.mem_pi.1 h12 i hi))⟩
      map_d := fun x => by
        refine Prod.ext ?_ (funext fun i => ?_)
        · refine Eq.trans (cone_coneIncl_d_fst_fst u x) ?_
          change _ = N.d x.1.1 + ∑ i : Fin (p - 1),
            if i.val + 1 = p - 1 then x.2 i + u.toLinearMap (x.1.2 i) else 0
          rw [add_assoc, ← sum_add_distrib]
          refine congrArg (N.d x.1.1 + ·) (sum_congr rfl fun i _ => ?_)
          split_ifs
          · exact add_comm _ _
          · exact add_zero _
        · change (N.d (x.2 i) + if _ : (i : ℕ) = 0 then 0 else x.2 ⟨i - 1, by omega⟩) +
              u.toLinearMap (((Mod.cone v).d x).1.2 i) =
            N.d (x.2 i + u.toLinearMap (x.1.2 i)) + if _ : (i : ℕ) = 0 then 0 else
              x.2 ⟨i - 1, by omega⟩ + u.toLinearMap (x.1.2 ⟨i - 1, by omega⟩)
          rw [cone_coneIncl_d_fst_snd]
          simp only [map_add, u.map_d]
          split_ifs <;> simp [add_assoc, add_left_comm] }
  let ι : Mod.cone (𝟙 N) ⟶ Mod.cone v :=
    { toLinearMap := (Mod.coneIncl u).toLinearMap.prodMap LinearMap.id
      map_mem := fun e z hz => Submodule.mem_prod.2
        ⟨(Mod.coneIncl u).map_mem e _ (Submodule.mem_prod.1 hz).1, (Submodule.mem_prod.1 hz).2⟩
      map_d := fun z => by
        refine Prod.ext ?_ rfl
        change v.toLinearMap ((Mod.cone (𝟙 N)).d z).1 = (Mod.cone u).d (v.toLinearMap z.1) + _
        rw [Mod.cone_d_fst, map_add, map_sum, v.map_d]
        simp only [apply_ite v.toLinearMap, map_zero]
        rfl }
  have hqs : q ≫ s = 𝟙 (Mod.cone v) - π ≫ ι := Mod.hom_ext fun x => by
    change _ = x - ι.toLinearMap (πL x)
    refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_)
    · exact (sub_self x.1.1).symm
    · exact (sub_zero x.1.2).symm
    · exact (sub_add_cancel_left (x.2 i) (u.toLinearMap (x.1.2 i))).symm
  let e : (toHomotopy A).obj (Mod.suspension M) ≅ (toHomotopy A).obj (Mod.cone v) :=
    { hom := (toHomotopy A).map s
      inv := (toHomotopy A).map q
      hom_inv_id := by
        rw [← Functor.map_comp, ← (toHomotopy A).map_id]
        exact congrArg _ (Mod.hom_ext fun x =>
          Prod.ext (Subsingleton.elim (α := (Mod.zero A).carrier) _ _) rfl)
      inv_hom_id := by
        rw [← Functor.map_comp, ← (toHomotopy A).map_id, functor_map_eq_iff, hqs]
        refine (((Mod.isNullHomotopic_cone_id N).comp_right π.toLinearMap π.map_mem
          π.map_d).comp_left ι.toLinearMap ι.map_mem ι.map_d).neg.congr fun x => ?_
        change -ι.toLinearMap (π.toLinearMap x) = (x - ι.toLinearMap (π.toLinearMap x)) - x
        abel }
  let c : (DerivedCategory.suspension A).obj (toDerived M) ≅ toDerived (Mod.cone v) :=
    (derivedQ A).mapIso e
  refine ⟨N, Mod.cone u, v, Iso.refl _, Iso.refl _, c, by simp [v], ?_, ?_⟩
  · change (toDerivedMap (Mod.coneProj u) ≫ 𝟙 _) ≫ c.hom = 𝟙 _ ≫ toDerivedMap (Mod.coneIncl v)
    refine (congrArg (· ≫ c.hom) (Category.comp_id _)).trans
      (Eq.trans ?_ (Category.id_comp _).symm)
    refine (Iso.eq_comp_inv c).1 ?_
    exact ((congrArg toDerivedMap (show Mod.coneProj u = Mod.coneIncl v ≫ q from
      Mod.hom_ext fun _ => rfl)).trans (toDerivedMap_comp _ _))
  · rw [Iso.refl_hom, CategoryTheory.Functor.map_id, Category.id_comp,
      suspension_map_toDerivedMap]
    change toDerivedMap (Mod.suspensionMap (-u)) ≫ 𝟙 _ =
      toDerivedMap s ≫ toDerivedMap (Mod.coneProj v)
    refine (Category.comp_id _).trans (Eq.trans ?_ (toDerivedMap_comp _ _))
    exact congrArg toDerivedMap (Mod.hom_ext fun x =>
      Prod.ext (Subsingleton.elim (α := (Mod.zero A).carrier) _ _) rfl)

end FurtherTheory.PDGTriangle
