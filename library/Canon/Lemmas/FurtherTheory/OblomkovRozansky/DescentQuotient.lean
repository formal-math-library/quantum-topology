import Canon.Lemmas.FurtherTheory.OblomkovRozansky.DescentBridge
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.StrictQuotient
import Canon.OblomkovRozansky.Descent

/-!
# The complex on the triples through the strict form

Let a space `S` lie over the triples `(X, Y, v)`.  The strict form of a factorization of zero on `S`
is the derived quotient, by the second copy of the Borel subgroup `B`, of its pullback to `B × S`,
pushed forward by the action as in the convolution.  The push-forward of the strict form to the
triples is the complex to which the factorization descends.

## Main results

* `FurtherTheory.quotientIso`: the isomorphism of complexes.
* `FurtherTheory.nonempty_descent_iso`: the descent of a factorization whose values are the regular
  maps from `𝔫`.
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky

namespace FurtherTheory

variable {n : ℕ} {S : BorelSpace Unit unitFunctions n 1}

/-! ### The product with the Borel subgroup -/

/-- The regular functions of a product with the Borel subgroup. -/
theorem mem_productRing_iff {a : borelSubgroup n × S.Point → ℂ} :
    a ∈ productRing S ↔ a ∈ prodRing (borelRing n) S.ring := by
  refine ⟨fun ha => ?_, fun ha => ?_⟩
  · exact comp_productRing_mem (f := fun z : borelSubgroup n × S.Point => z)
      (fun i j => fst_mem_prodRing (entry_mem_borelRing i j))
      (fun i => fst_mem_prodRing (inv_entry_mem_borelRing i)) (fun _ => snd_mem_prodRing) ha
  · exact comp_prodRing_mem ha (φ := fun z : ProductPoint S => z)
      (fun _ hc => (productElement S).regular _ hc) fun _ => point_mem_productRing

/-- The point `b z` of a point `(b, z)`. -/
def movedPoint (y : ProductPoint S) : S.Point :=
  borelIncl Unit n y.1 • y.2

theorem comp_movedPoint_mem {a : S.Point → ℂ} (ha : a ∈ S.ring) :
    (fun y : ProductPoint S => a (movedPoint y)) ∈ productRing S :=
  comp_prodRing_mem (S.regular_smul a ha)
    (φ := fun y : ProductPoint S => (borelIncl Unit n y.1, y.2))
    (fun _ hc => (productElement S).regular _ (comp_borelIncl_mem hc))
    fun _ hc => point_mem_productRing hc

/-- `B` leaves the point `b z` in place, and `T_sc` moves it. -/
theorem movedPoint_smul (h : EquivGroup Unit n 1) (y : ProductPoint S) :
    movedPoint (h • y) = scalingPart n h • movedPoint y := by
  show borelIncl Unit n (y.1 * (h.2.1 0)⁻¹) • h • y.2 = scalingPart n h • borelIncl Unit n y.1 • y.2
  rw [← SemigroupAction.mul_smul, ← SemigroupAction.mul_smul]
  refine congrArg (· • y.2) (Prod.ext rfl (Prod.ext (funext fun k => ?_) ?_))
  · obtain rfl : k = 0 := Subsingleton.elim _ _
    simp [scalingPart, borelIncl]
  · simp [scalingPart, borelIncl]

theorem movedPoint_inv_smul {h : EquivGroup Unit n 1} (hh : scalingPart n h = 1)
    (y : ProductPoint S) : movedPoint (h⁻¹ • y) = movedPoint y := by
  rw [movedPoint_smul, map_inv, hh, inv_one]
  exact one_smul (EquivGroup Unit n 1) _

/-- The action of an element evaluates at its inverse. -/
theorem movedPoint_evaluationPoint (h : EquivGroup Unit n 1) (y : ProductPoint S) :
    movedPoint (evaluationPoint (h, y)) = h⁻¹ • movedPoint y := by
  show borelIncl Unit n ((h.2.1 0)⁻¹ * (y.1 * ((scalingPart n h)⁻¹.2.1 0)⁻¹)) •
    (scalingPart n h)⁻¹ • y.2 = h⁻¹ • borelIncl Unit n y.1 • y.2
  rw [← SemigroupAction.mul_smul, ← SemigroupAction.mul_smul]
  refine congrArg (· • y.2) (Prod.ext rfl (Prod.ext (funext fun k => ?_) ?_))
  · obtain rfl : k = 0 := Subsingleton.elim _ _
    simp [scalingPart, borelIncl]
  · simp [scalingPart, borelIncl]

theorem fst_evaluationPoint (h : EquivGroup Unit n 1) (y : ProductPoint S) :
    (evaluationPoint (h, y)).1 = (h.2.1 0)⁻¹ * y.1 := by
  show (h.2.1 0)⁻¹ * (y.1 * ((1 : borelSubgroup n)⁻¹)⁻¹) = _
  simp

/-- The point `(b, b⁻¹ z)`. -/
abbrev pointAbove (z : S.Point) (b : borelSubgroup n) : (productSpace S).Point :=
  (actionProjection S).equiv.symm (z, b)

theorem movedPoint_pointAbove (z : S.Point) (b : borelSubgroup n) :
    movedPoint (pointAbove z b) = z :=
  borelIncl_smul_inv S b z

theorem pointAbove_movedPoint (y : (productSpace S).Point) : pointAbove (movedPoint y) y.1 = y :=
  Prod.ext rfl (borelIncl_inv_smul S y.1 y.2)

/-! ### The forms -/

variable {P : MixedFactorization S fun _ => 0}

/-- The form on the points `(b, z)` of a section of the strict form. -/
def quotientForm (m : S.regularModule (strictObj P).carrier) :
    Finset (Root n 1) → (productSpace S).Point → P.carrier :=
  fun V y => (m.1 (movedPoint y)).1 V y.1

theorem quotientForm_mem_cochains (m : S.regularModule (strictObj P).carrier) :
    quotientForm m ∈ (productSpace S).cochains P.carrier := fun V => by
  refine regularMaps_induction (P := fun f : S.Point → (strictObj P).carrier =>
    (fun y : (productSpace S).Point => (f (movedPoint y)).1 V y.1) ∈
      regularMaps (productRing S) P.carrier) m.2 (fun a ha w => ?_) fun f g hf hg => add_mem hf hg
  exact smul_mem_regularMaps (comp_movedPoint_mem ha) (comp_mem_regularMaps
    (fun y : (productSpace S).Point => y.1) (productElement S).regular (w.2.1 V))

theorem quotientForm_mem (m : S.regularModule (strictObj P).carrier) :
    quotientForm m ∈ invariantCochains (productPullback P) := by
  refine ⟨quotientForm_mem_cochains m, fun t => funext fun V => funext fun y => ?_⟩
  have h := congrFun (congrFun ((mem_fibreModule_iff.1 (m.1 (movedPoint y)).2).2 t) V) y.1
  refine Eq.trans ?_ h
  show (monomialWeight Unit V ((), t, 1) : ℂ) • P.rep (strongIncl Unit n 1 ((), t, 1))
    ((m.1 (movedPoint ((strongIncl Unit n 1 ((), t, 1))⁻¹ • y))).1 V _) = _
  rw [movedPoint_inv_smul rfl]
  rfl

theorem pointAbove_regular {m : Finset (Root n 1) → (productSpace S).Point → P.carrier}
    (hm : m ∈ (productSpace S).cochains P.carrier) (V : Finset (Root n 1)) :
    (fun q : S.Point × borelSubgroup n => m V (pointAbove q.1 q.2)) ∈
      regularMaps (prodRing S.ring (borelRing n)) P.carrier :=
  comp_mem_regularMaps (fun q : S.Point × borelSubgroup n => pointAbove q.1 q.2)
    (fun a ha => ((actionProjection S).ring_iff a).1 (mem_productRing_iff.1 ha)) (hm V)

theorem pointAbove_mem {m : Finset (Root n 1) → (productSpace S).Point → P.carrier}
    (hm : m ∈ invariantCochains (productPullback P)) (z : S.Point) :
    (fun V b => m V (pointAbove z b)) ∈
      (actionProjection S).fibreModule ((forgetBorel S).pullRep P.rep) := by
  refine mem_fibreModule_iff.2 ⟨fun V => section_vec_mem_regularMaps (pointAbove_regular hm.1 V) z,
    fun t => funext fun V => funext fun (b : borelSubgroup n) => ?_⟩
  refine Eq.trans ?_ (congrFun (congrFun (hm.2 t) V) (pointAbove z b))
  have h := pointAbove_movedPoint ((strongIncl Unit n 1 ((), t, 1))⁻¹ • pointAbove z b)
  rw [movedPoint_inv_smul rfl, movedPoint_pointAbove] at h
  exact congrArg (fun y => (monomialWeight Unit V ((), t, 1) : ℂ) •
    P.rep (strongIncl Unit n 1 ((), t, 1)) (m V y)) h

theorem forgetBorel_comap_pointAbove {W V : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup V]
    [Module ℂ V] (f : S.Field W V) (T : Finset (Root n 1)) (y : (productSpace S).Point) :
    (forgetBorel S).comap f (T.map (Root.inner (1 : Fin 2))) (pointAbove (movedPoint y) y.1) =
      f T y.2 := by
  refine (congrFun (Forms.comap_apply_map _ f T) _).trans ?_
  exact congrArg (f T) (borelIncl_inv_smul S y.1 y.2)

/-- The differentials correspond. -/
theorem quotientForm_diff (m : S.regularModule (strictObj P).carrier) (V : Finset (Root n 1))
    (y : (productSpace S).Point) :
    ((strictObj P).diff ∅ (movedPoint y) (m.1 (movedPoint y))).1 V y.1 =
      (productPullback P).total (quotientForm m) V y := by
  let w := m.1 (movedPoint y)
  have hw : ∀ T : Finset (Root n 1), LinearMap.id (R := ℂ)
      ((actionProjection S).fibreConst ((forgetBorel S).pullRep P.rep) w (T.map (Root.inner 1))
        (pointAbove (movedPoint y) y.1)) = quotientForm m T y :=
    fun T => fibreConst_inner w (movedPoint y) T y.1
  refine (diff_strictObj_apply (P := P) w (movedPoint y) V y.1).trans (congrArg₂ (· + ·) ?_ ?_)
  · refine ceOn_inner_apply (S' := borelProduct S) (S := productSpace S)
      (ρ' := (productPullback P).rep) (z := pointAbove (movedPoint y) y.1) (z' := y) LinearMap.id 1
      ((forgetBorel S).isRationalRep_pullRep P.rational) (productPullback P).rational
      (Projection.fibreConst_mem w) (quotientForm_mem_cochains m) hw (fun T a t => ?_) V
    refine (mapRep_fibreConst_inner w (movedPoint y) T y.1 _).trans ?_
    have hc : (Root.inner (1 : Fin 2) a).copy = 1 := rfl
    have h : restrictHom Unit n (innerCopy (1 : Fin 2)) (rootSubgroup (Root.inner 1 a) t) =
      rootSubgroup a t := restrictHom_rootSubgroup_map (innerCopy 1) a t
    have hb : translate (rootSubgroup (G := Unit) (Root.inner (1 : Fin 2) a) t)⁻¹ y.1 =
        ((rootSubgroup (G := Unit) a t)⁻¹ • y).1 :=
      (translate_eq_rightTranslate (by simp [rootSubgroup, hc]) y.1).trans
        (congrArg (rightTranslate · y.1) (by rw [map_inv, h]))
    show _ = P.rep (rootSubgroup a t) ((m.1 (movedPoint ((rootSubgroup a t)⁻¹ • y))).1 T
      ((rootSubgroup a t)⁻¹ • y).1)
    rw [movedPoint_inv_smul rfl, h, hb]
  · exact act_inner_apply (S' := borelProduct S) (S := productSpace S)
      (z := pointAbove (movedPoint y) y.1) (z' := y) (σ := P.sign) (τ := (productPullback P).sign)
      (τ' := (productPullback P).sign) LinearMap.id 1 LinearMap.id (fun _ => rfl) (fun _ => rfl)
      (fun T w => (congrArg (fun d : P.carrier →ₗ[ℂ] P.carrier => d w)
        (forgetBorel_comap_pointAbove P.diff T y)).trans
          (congrArg (fun d : P.carrier →ₗ[ℂ] P.carrier => d w)
            (productSnd_comap_apply P.diff T y)).symm)
      hw V

/-- The maps correspond. -/
theorem quotientForm_map {Q : MixedFactorization S fun _ => 0} (f : P ⟶ Q)
    (m : S.regularModule (strictObj P).carrier) (V : Finset (Root n 1))
    (y : (productSpace S).Point) :
    ((strictMap f).field ∅ (movedPoint y) (m.1 (movedPoint y))).1 V y.1 =
      (productSpace S).act P.sign Q.sign ((productSnd S).comap f.field) (quotientForm m) V y := by
  let w := m.1 (movedPoint y)
  have hw : ∀ T : Finset (Root n 1), LinearMap.id (R := ℂ)
      ((actionProjection S).fibreConst ((forgetBorel S).pullRep P.rep) w (T.map (Root.inner 1))
        (pointAbove (movedPoint y) y.1)) = quotientForm m T y :=
    fun T => fibreConst_inner w (movedPoint y) T y.1
  have hV : Root.join (1 : Fin 2) ∅ V = V.map (Root.inner 1) := by
    rw [Root.join, Finset.map_empty, Finset.empty_union]
  refine ((congrArg (fun c : ℂ => c • (_ : Q.carrier)) (Root.joinSign_empty (1 : Fin 2) V)).trans
    (one_smul ℂ (_ : Q.carrier))).trans ((congrArg (fun T => (borelProduct S).act P.sign Q.sign
      ((forgetBorel S).comap f.field) ((actionProjection S).fibreConst
        ((forgetBorel S).pullRep P.rep) w) T (pointAbove (movedPoint y) y.1)) hV).trans ?_)
  exact act_inner_apply (S' := borelProduct S) (S := productSpace S)
    (z := pointAbove (movedPoint y) y.1) (z' := y) (σ := P.sign) (σ' := Q.sign) (τ := P.sign)
    (τ' := Q.sign) LinearMap.id 1 LinearMap.id (fun _ => rfl) (fun _ => rfl)
    (fun T w => (congrArg (fun d : P.carrier →ₗ[ℂ] Q.carrier => d w)
      (forgetBorel_comap_pointAbove f.field T y)).trans
        (congrArg (fun d : P.carrier →ₗ[ℂ] Q.carrier => d w)
          (productSnd_comap_apply f.field T y)).symm) hw V

/-- The actions correspond. -/
theorem quotientForm_rep (h : EquivGroup Unit n 1) (m : S.regularModule (strictObj P).carrier) :
    quotientForm (P := P) (regularMapsRep S (strictObj P).rep h m) =
      actCochain (productPullback P).rep h (quotientForm (P := P) m) := by
  funext V y
  show ((h.2.2.2 : ℂ)⁻¹ ^ V.card) •
      P.rep (restrictHom Unit n (innerCopy (1 : Fin 2)) (extendHom Unit n 1 h))
        ((m.1 (h⁻¹ • movedPoint y)).1 V (translate (extendHom Unit n 1 h)⁻¹ y.1)) =
    (monomialWeight Unit V (scalingStrong n h) : ℂ) •
      P.rep (strongIncl Unit n 1 (scalingStrong n h)) ((m.1 (movedPoint (translatePoint
        (h.2.1 0)⁻¹ ((strongIncl Unit n 1 (scalingStrong n h))⁻¹ • y)))).1 V (translatePoint
          (h.2.1 0)⁻¹ ((strongIncl Unit n 1 (scalingStrong n h))⁻¹ • y)).1)
  rw [restrictHom_extendHom_inner, translate_extendHom, strongIncl_scalingStrong,
    monomialWeight_scalingStrong]
  have e := movedPoint_evaluationPoint h y
  have hy := fst_evaluationPoint h y
  unfold evaluationPoint at e hy
  rw [e, hy]

/-! ### The isomorphism -/

variable (π : TripleMap S)

/-- The sections of the strict form are the invariant forms. -/
def quotientEquiv : (pushedComplex π (strictObj P) (isStrict_strictObj P)).carrier
    ≃ₗ[FreeTriple.functions n] (descendedComplex π P).carrier where
  toFun m := ⟨quotientForm m, quotientForm_mem m⟩
  map_add' _ _ := rfl
  map_smul' f m := Subtype.ext (funext fun V => funext fun y =>
    congrArg (fun p => f.1 p • (m.1 (movedPoint y)).1 V y.1) (map_smul π.1 _ y.2))
  invFun m := ⟨fun z => ⟨fun V b => m.1 V (pointAbove z b), pointAbove_mem m.2 z⟩,
    codRestrict_mem_regularMaps (f := fun z V b => m.1 V (pointAbove z b))
      (regularMaps_pi fun V => curry_vec_mem_regularMaps (pointAbove_regular m.2.1 V)) _⟩
  left_inv m := Subtype.ext (funext fun z => Subtype.ext (funext fun V => funext fun b =>
    congrArg (fun z => (m.1 z).1 V b) (movedPoint_pointAbove z b)))
  right_inv m := Subtype.ext (funext fun V => funext fun y =>
    congrArg (m.1 V) (pointAbove_movedPoint y))

/-- The strict form of a factorization pushes forward to its complex on the triples. -/
def quotientIso : pushedComplex π (strictObj P) (isStrict_strictObj P) ≅ descendedComplex π P :=
  isoOfEquiv (Q := pushedComplex π (strictObj P) (isStrict_strictObj P))
    (Q' := descendedComplex π P) (quotientEquiv π)
    (fun h m => Subtype.ext (quotientForm_rep h m)) (fun _ => rfl)
    fun m => Subtype.ext (funext fun V => funext fun y => quotientForm_diff m V y)

/-- The sections of a factorization without corrections are quasi-isomorphic to those of its strict
form. -/
theorem exists_bijective_homologyMap (hP : ∀ T, T ≠ ∅ → P.diff T = 0)
    (hs : IsStrict P.rep P.rep 1 P.diff) :
    ∃ f : pushedComplex π P hs ⟶ pushedComplex π (strictObj P) (isStrict_strictObj P),
      Function.Bijective (PeriodicComplex.homologyMap f) := by
  let i := quotientIso (P := P) π
  have h : ∀ a, PeriodicComplex.homologyMap i.hom (PeriodicComplex.homologyMap
      (toQuotient π hP hs ≫ i.inv) a) = PeriodicComplex.homologyMap (toQuotient π hP hs) a :=
    fun a => by
      obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ a
      exact congrArg Submodule.Quotient.mk (Subtype.ext (congrArg (fun f => f.linear m.1)
        ((Category.assoc _ _ _).trans ((congrArg (toQuotient π hP hs ≫ ·) i.inv_hom_id).trans
          (Category.comp_id _)))))
  have h' : ∀ a, PeriodicComplex.homologyMap i.inv (PeriodicComplex.homologyMap i.hom a) = a :=
    fun a => by
      obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ a
      exact congrArg Submodule.Quotient.mk (Subtype.ext (congrArg (fun f => f.linear m.1)
        i.hom_inv_id))
  have hb := bijective_homologyMap_toQuotient π hP hs
  refine ⟨toQuotient π hP hs ≫ i.inv, fun a b e => hb.1 ?_, fun b => ?_⟩
  · rw [← h a, ← h b, e]
  · obtain ⟨a, ha⟩ := hb.2 (PeriodicComplex.homologyMap i.hom b)
    refine ⟨a, ?_⟩
    rw [← h' b, ← ha, ← h a, h']

/-- On the triples themselves this is the descent. -/
theorem nonempty_descent_iso_descendedComplex
    (P : MixedFactorization (freeTripleSpace n) fun _ => 0) :
    Nonempty ((descent n).obj P ≅ descendedComplex (identityMap n) P) :=
  ⟨Iso.refl _⟩

/-- The descent of a factorization `P` of zero on the triples `(X, Y, v)` whose values are the
regular maps from `𝔫` to those of a factorization `R` on the points `((X, Y, v), Y')` is the complex
of the invariants of `R`. -/
theorem nonempty_descent_iso {P : MixedFactorization (freeTripleSpace n) fun _ => 0}
    {R : MixedFactorization (restrictedSpace n) fun _ => 0}
    (e : P.carrier ≃ₗ[ℂ] fibreMaps n R.carrier)
    (hdiff : ∀ T p u A, (e (P.diff T p u)).1 A = R.diff T (p, A) ((e u).1 A))
    (hsign : ∀ u A, (e (P.sign u)).1 A = R.sign ((e u).1 A))
    (hrep : ∀ h u A, (e (P.rep h u)).1 A = R.rep h ((e u).1 ((diagonalHom n h)⁻¹ • A))) :
    Nonempty ((descent n).obj P ≅ invariantComplex R) :=
  (nonempty_strictSections_iso e hdiff hsign hrep).map ((quotientIso (identityMap n)).symm.trans ·)

end FurtherTheory
