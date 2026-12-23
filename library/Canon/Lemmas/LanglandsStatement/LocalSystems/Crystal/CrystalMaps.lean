import Canon.Lemmas.LanglandsStatement.LocalSystems.Crystal.DeRhamMorphism

/-!
# Maps of the torsors at the points of the de Rham space

A natural family of maps between the torsors of two transports at the points of `X_dR` comes from
exactly one map of the torsors on `X` that commutes with the transports, and such maps respect
connections. So torsors with connection are a full subcategory of the natural families.

## Main results

* `DeRhamCrystal.existsUnique_hom_of_natural`: fullness and faithfulness.
* `DeRhamCrystal.comm_of_commutesWithTransport`: the maps respect connections.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.diagonalNeighbourhood (firstOver firstFst firstSnd)

namespace DeRhamCrystal

variable {k : Type u} [CommRing k] {G X : Over (Spec (CommRingCat.of k))} [GrpObj G]

/-- **A map that commutes with the transports of two connections respects the connections.** -/
theorem comm_of_commutesWithTransport [IsSeparated X.hom] {A B : TorsorWithConnection G X}
    {σ : Transport A.torsor.proj fun _ _ _ a b => IsClose a b}
    (hσ : σ.Extends A.connection.firstTransport)
    {σ' : Transport B.torsor.proj fun _ _ _ a b => IsClose a b}
    (hσ' : σ'.Extends B.connection.firstTransport) {φ : A.torsor ⟶ B.torsor}
    (hφ : CommutesWithTransport σ σ' φ) :
    SchemeTorsor.pullbackMap (firstSnd X) φ ≫ B.connection.iso.hom =
      A.connection.iso.hom ≫ SchemeTorsor.pullbackMap (firstFst X) φ := by
  refine SchemeTorsor.Hom.ext ((B.torsor.isPullback_pullbackFst _).hom_ext ?_ ?_)
  · refine hom_ext_affinePoints fun T _ _ q => ?_
    let c := q ≫ (A.torsor.pullback (firstSnd X)).proj
    let p := q ≫ A.torsor.pullbackFst (firstSnd X)
    have hp : p ≫ A.torsor.proj = c ≫ firstSnd X := by
      simp [p, c, SchemeTorsor.pullbackFst_proj]
    have hc : IsClose (p ≫ A.torsor.proj) (c ≫ firstFst X) := hp ▸ isClose_firstOver c
    have hp' : (p ≫ φ.hom) ≫ B.torsor.proj = c ≫ firstSnd X := by
      rw [Category.assoc, SchemeTorsor.Hom.hom_proj, hp]
    have hl : (A.torsor.isPullback_pullbackFst (firstSnd X)).lift p c hp = q := by
      apply (A.torsor.isPullback_pullbackFst (firstSnd X)).hom_ext <;> simp [p, c]
    have hl' : (B.torsor.isPullback_pullbackFst (firstSnd X)).lift (p ≫ φ.hom) c hp' =
        q ≫ (SchemeTorsor.pullbackMap (firstSnd X) φ).hom := by
      apply (B.torsor.isPullback_pullbackFst (firstSnd X)).hom_ext <;>
        simp [p, c, SchemeTorsor.pullbackMap_fst]
    have key := hφ T p (c ≫ firstFst X) hc (hp' ▸ isClose_firstOver c)
    rw [hσ c p hp hc, hσ' c _ hp' _] at key
    change (B.torsor.isPullback_pullbackFst (firstSnd X)).lift (p ≫ φ.hom) c hp' ≫ _ =
      ((A.torsor.isPullback_pullbackFst (firstSnd X)).lift p c hp ≫ _) ≫ φ.hom at key
    rw [hl, hl'] at key
    simpa [SchemeTorsor.pullbackMap_fst] using key
  · simp

variable {T : Type u} [CommRing T] [Algebra k T]

/-- A point lifts its point over the reduced quotient. -/
theorem isLift_self {z : (Spec (.of (T ⧸ nilradical T))).asOver (Spec (.of k)) ⟶ X}
    {a : (Spec (.of T)).asOver (Spec (.of k)) ⟶ X}
    (hz : algHomEquivSpec (Ideal.Quotient.mkₐ k (nilradical T)) ≫ a = z) :
    IsLift z (𝟙 _) a := by
  intro T' _ _ w φ hw
  rw [Category.comp_id] at hw
  have e : (reducedMap φ).comp (Ideal.Quotient.mkₐ k (nilradical T)) =
      (Ideal.Quotient.mkₐ k (nilradical T')).comp φ := AlgHom.ext fun _ => rfl
  rw [hw, ← hz, ← algHomEquivSpec_comp_assoc, ← algHomEquivSpec_comp_assoc, e]

variable {P : SchemeTorsor G X} {τ : Transport P.proj fun _ _ _ a b => IsClose a b}
  {z : (Spec (.of (T ⧸ nilradical T))).asOver (Spec (.of k)) ⟶ X}
  {U : SchemeTorsor G ((Spec (.of T)).asOver (Spec (.of k)))}
  (e : ∀ {N : Over (Spec (CommRingCat.of k))}
    {f : N ⟶ (Spec (.of T)).asOver (Spec (.of k))} {a : N ⟶ X},
      IsLift z f a → SchemeTorsor.MapOver f (P.pullback a) U)

/-- The point of the torsor at `z` given by a point of `P` over a lift of `z`. -/
def valueAt {N : Over (Spec (CommRingCat.of k))} {f : N ⟶ (Spec (.of T)).asOver (Spec (.of k))}
    {a : N ⟶ X} (ha : IsLift z f a) (p : N ⟶ P.tot) (hp : p ≫ P.proj = a) : N ⟶ U.tot :=
  (P.isPullback_pullbackFst a).lift p (𝟙 N) (by rw [hp, Category.id_comp]) ≫ (e ha).hom

/-- It lies over the map to the spectrum. -/
theorem valueAt_proj {N : Over (Spec (CommRingCat.of k))}
    {f : N ⟶ (Spec (.of T)).asOver (Spec (.of k))} {a : N ⟶ X} (ha : IsLift z f a)
    (p : N ⟶ P.tot) (hp : p ≫ P.proj = a) : valueAt @e ha p hp ≫ U.proj = f := by
  rw [valueAt, Category.assoc, (e ha).isPullback.w, ← Category.assoc, IsPullback.lift_snd,
    Category.id_comp]

/-- A point is determined by its value. -/
theorem eq_of_valueAt_eq {N : Over (Spec (CommRingCat.of k))}
    {f : N ⟶ (Spec (.of T)).asOver (Spec (.of k))} {a : N ⟶ X} (ha : IsLift z f a)
    {p p' : N ⟶ P.tot} (hp : p ≫ P.proj = a) (hp' : p' ≫ P.proj = a)
    (h : valueAt @e ha p hp = valueAt @e ha p' hp') : p = p' := by
  have h' := (e ha).isPullback.hom_ext h (by rw [IsPullback.lift_snd, IsPullback.lift_snd])
  simpa using congrArg (· ≫ P.pullbackFst a) h'

/-- The value commutes with the action. -/
theorem valueAt_act {N : Over (Spec (CommRingCat.of k))}
    {f : N ⟶ (Spec (.of T)).asOver (Spec (.of k))} {a : N ⟶ X} (ha : IsLift z f a)
    (p : N ⟶ P.tot) (hp : p ≫ P.proj = a) (g : N ⟶ G) (hpg) :
    valueAt @e ha (lift p g ≫ P.act) hpg = lift (valueAt @e ha p hp) g ≫ U.act := by
  let s := (P.isPullback_pullbackFst a).lift p (𝟙 N) (by rw [hp, Category.id_comp])
  have hs : (P.isPullback_pullbackFst a).lift (lift p g ≫ P.act) (𝟙 N)
      (by rw [hpg, Category.id_comp]) = lift s g ≫ (P.pullback a).act := by
    apply (P.isPullback_pullbackFst a).hom_ext
    · simp [s, SchemeTorsor.act_pullbackFst, comp_lift_assoc]
    · simp [s, (P.pullback a).act_proj]
  rw [valueAt, hs, Category.assoc, (e ha).act_hom, comp_lift_assoc]
  simp [valueAt, s]

/-- Transporting a point along a map of lifts does not change its value. -/
theorem valueAt_map (hτ : τ.IsEquivariant) (he : IsTorsorAt τ z @e) {T₁ : Type u} [CommRing T₁]
    [Algebra k T₁] {N' : Over (Spec (CommRingCat.of k))}
    {g : (Spec (.of T₁)).asOver (Spec (.of k)) ⟶ N'}
    {f : (Spec (.of T₁)).asOver (Spec (.of k)) ⟶ (Spec (.of T)).asOver (Spec (.of k))}
    {f' : N' ⟶ (Spec (.of T)).asOver (Spec (.of k))}
    {a : (Spec (.of T₁)).asOver (Spec (.of k)) ⟶ X} {a' : N' ⟶ X} (ha : IsLift z f a)
    (ha' : IsLift z f' a') (hg : g ≫ f' = f)
    (p : (Spec (.of T₁)).asOver (Spec (.of k)) ⟶ P.tot) (hp : p ≫ P.proj = a) :
    ∃ h : IsClose (p ≫ P.proj) (g ≫ a'),
      valueAt @e ha p hp =
        (P.isPullback_pullbackFst a').lift (τ.map p (g ≫ a') h) g (τ.map_proj _ _ _) ≫
          (e ha').hom := by
  have h : IsClose (p ≫ P.proj) (g ≫ a') := by
    rw [hp]
    have h₁ := ha.isClose ha' hg (𝟙 _)
    rwa [Category.id_comp, Category.id_comp] at h₁
  obtain ⟨m, hm⟩ := exists_mapOver_close hτ g a a' fun _ _ _ w => ha.isClose ha' hg w
  refine ⟨h, ?_⟩
  rw [valueAt, ← he ha ha' m hg hm, ← Category.assoc]
  refine congrArg (· ≫ (e ha').hom) ((P.isPullback_pullbackFst a').hom_ext ?_ ?_)
  · rw [IsPullback.lift_fst, Category.assoc]
    have hs₁ : (P.isPullback_pullbackFst a).lift p (𝟙 _) (by rw [hp, Category.id_comp]) ≫
        P.pullbackFst a = p := IsPullback.lift_fst _ _ _ _
    have hs₂ : (P.isPullback_pullbackFst a).lift p (𝟙 _) (by rw [hp, Category.id_comp]) ≫
        (P.pullback a).proj ≫ g ≫ a' = g ≫ a' := by
      rw [← Category.assoc, IsPullback.lift_snd, Category.id_comp]
    rw [hm T₁ _ (by rw [hs₁, hs₂]; exact h)]
    exact τ.map_congr hs₁ hs₂
  · rw [IsPullback.lift_snd, Category.assoc, m.isPullback.w, ← Category.assoc,
      IsPullback.lift_snd, Category.id_comp]

variable {Q : SchemeTorsor G X} {τ' : Transport Q.proj fun _ _ _ a b => IsClose a b}
  (U : ∀ (T : Type u) [CommRing T] [Algebra k T],
    ((Spec (.of (T ⧸ nilradical T))).asOver (Spec (.of k)) ⟶ X) →
      SchemeTorsor G ((Spec (.of T)).asOver (Spec (.of k))))
  (U' : ∀ (T : Type u) [CommRing T] [Algebra k T],
    ((Spec (.of (T ⧸ nilradical T))).asOver (Spec (.of k)) ⟶ X) →
      SchemeTorsor G ((Spec (.of T)).asOver (Spec (.of k))))
  (μ : ∀ {T T' : Type u} [CommRing T] [Algebra k T] [CommRing T'] [Algebra k T'] (φ : T →ₐ[k] T')
    (z : (Spec (.of (T ⧸ nilradical T))).asOver (Spec (.of k)) ⟶ X) z',
      z' = algHomEquivSpec (reducedMap φ) ≫ z →
        SchemeTorsor.MapOver (algHomEquivSpec φ) (U T' z') (U T z))
  (μ' : ∀ {T T' : Type u} [CommRing T] [Algebra k T] [CommRing T'] [Algebra k T'] (φ : T →ₐ[k] T')
    (z : (Spec (.of (T ⧸ nilradical T))).asOver (Spec (.of k)) ⟶ X) z',
      z' = algHomEquivSpec (reducedMap φ) ≫ z →
        SchemeTorsor.MapOver (algHomEquivSpec φ) (U' T' z') (U' T z))
  (ε : ∀ (T : Type u) [CommRing T] [Algebra k T] z {N : Over (Spec (CommRingCat.of k))}
    {f : N ⟶ (Spec (.of T)).asOver (Spec (.of k))} {a : N ⟶ X},
      IsLift z f a → SchemeTorsor.MapOver f (P.pullback a) (U T z))
  (ε' : ∀ (T : Type u) [CommRing T] [Algebra k T] z {N : Over (Spec (CommRingCat.of k))}
    {f : N ⟶ (Spec (.of T)).asOver (Spec (.of k))} {a : N ⟶ X},
      IsLift z f a → SchemeTorsor.MapOver f (Q.pullback a) (U' T z))
  (n : ∀ (T : Type u) [CommRing T] [Algebra k T] z, U T z ⟶ U' T z)

/-- **A natural family of maps at the points of the de Rham space comes from exactly one map of
torsors**, which commutes with the transports. -/
theorem existsUnique_hom_of_natural (hτ : τ.IsEquivariant) (hτ' : τ'.IsEquivariant)
    (hε : ∀ (T : Type u) [CommRing T] [Algebra k T] z, IsTorsorAt τ z (@ε T _ _ z))
    (hε' : ∀ (T : Type u) [CommRing T] [Algebra k T] z, IsTorsorAt τ' z (@ε' T _ _ z))
    (hμ : ∀ {T T' : Type u} [CommRing T] [Algebra k T] [CommRing T'] [Algebra k T']
      (φ : T →ₐ[k] T') z z' (hz : z' = algHomEquivSpec (reducedMap φ) ≫ z)
      {N : Over (Spec (CommRingCat.of k))} {f : N ⟶ (Spec (.of T')).asOver (Spec (.of k))}
      {a : N ⟶ X} (ha : IsLift z' f a),
        (ε T' z' ha).hom ≫ (μ φ z z' hz).hom = (ε T z (ha.comp_map hz)).hom)
    (hμ' : ∀ {T T' : Type u} [CommRing T] [Algebra k T] [CommRing T'] [Algebra k T']
      (φ : T →ₐ[k] T') z z' (hz : z' = algHomEquivSpec (reducedMap φ) ≫ z)
      {N : Over (Spec (CommRingCat.of k))} {f : N ⟶ (Spec (.of T')).asOver (Spec (.of k))}
      {a : N ⟶ X} (ha : IsLift z' f a),
        (ε' T' z' ha).hom ≫ (μ' φ z z' hz).hom = (ε' T z (ha.comp_map hz)).hom)
    (hn : ∀ {T T' : Type u} [CommRing T] [Algebra k T] [CommRing T'] [Algebra k T']
      (φ : T →ₐ[k] T') z z' hz,
        (n T' z').hom ≫ (μ' φ z z' hz).hom = (μ φ z z' hz).hom ≫ (n T z).hom) :
    ∃! φ : P ⟶ Q, CommutesWithTransport τ τ' φ ∧
      ∀ (T : Type u) [CommRing T] [Algebra k T] z
        (a : (Spec (.of T)).asOver (Spec (.of k)) ⟶ X) (ha : IsLift z (𝟙 _) a)
        (p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ P.tot) (hp : p ≫ P.proj = a),
          valueAt (@ε' T _ _ z) ha (p ≫ φ.hom) (by rw [Category.assoc, φ.hom_proj, hp]) =
            valueAt (@ε T _ _ z) ha p hp ≫ (n T z).hom := by
  -- the image of a point
  have hex : ∀ (T : Type u) [CommRing T] [Algebra k T]
      (p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ P.tot),
      ∃ (r : (Spec (.of T)).asOver (Spec (.of k)) ⟶ Q.tot) (hr : r ≫ Q.proj = p ≫ P.proj),
        ∀ z (ha : IsLift z (𝟙 _) (p ≫ P.proj)),
          valueAt (@ε' T _ _ z) ha r hr = valueAt (@ε T _ _ z) ha p rfl ≫ (n T z).hom := by
    intro T _ _ p
    let z := algHomEquivSpec (Ideal.Quotient.mkₐ k (nilradical T)) ≫ p ≫ P.proj
    let E := ε' T z (isLift_self (a := p ≫ P.proj) rfl)
    let s := E.isPullback.lift (valueAt (@ε T _ _ z) (isLift_self rfl) p rfl ≫ (n T z).hom) (𝟙 _)
      (by rw [Category.assoc, SchemeTorsor.Hom.hom_proj, valueAt_proj, Category.id_comp])
    have hr : (s ≫ Q.pullbackFst (p ≫ P.proj)) ≫ Q.proj = p ≫ P.proj := by
      rw [Category.assoc, SchemeTorsor.pullbackFst_proj, ← Category.assoc, IsPullback.lift_snd,
        Category.id_comp]
    refine ⟨s ≫ Q.pullbackFst _, hr, fun z' ha => ?_⟩
    obtain rfl : z' = z := by
      have h := ha T (𝟙 _) (AlgHom.id k T)
        ((Category.id_comp _).trans (Over.OverMorphism.ext (Spec.map_id (CommRingCat.of T)).symm))
      rw [Category.id_comp, show reducedMap (AlgHom.id k T) = AlgHom.id k _ from
        Ideal.Quotient.algHom_ext _ (AlgHom.ext fun _ => rfl)] at h
      rw [show algHomEquivSpec (AlgHom.id k (T ⧸ nilradical T)) = 𝟙 _ from
        Over.OverMorphism.ext (Spec.map_id (CommRingCat.of _)), Category.id_comp] at h
      exact h.symm
    have hs : (Q.isPullback_pullbackFst (p ≫ P.proj)).lift (s ≫ Q.pullbackFst _) (𝟙 _)
        (by rw [hr, Category.id_comp]) = s := by
      apply (Q.isPullback_pullbackFst (p ≫ P.proj)).hom_ext
      · rw [IsPullback.lift_fst]
      · rw [IsPullback.lift_snd, IsPullback.lift_snd]
    exact (congrArg (· ≫ E.hom) hs).trans (E.isPullback.lift_fst _ _ _)
  choose pt hpt hval using hex
  have huni : ∀ (T : Type u) [CommRing T] [Algebra k T]
      (p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ P.tot)
      (r : (Spec (.of T)).asOver (Spec (.of k)) ⟶ Q.tot) z a (ha : IsLift z (𝟙 _) a)
      (hp : p ≫ P.proj = a) (hr : r ≫ Q.proj = a),
      valueAt (@ε' T _ _ z) ha r hr = valueAt (@ε T _ _ z) ha p hp ≫ (n T z).hom → pt T p = r := by
    rintro T _ _ p r z _ ha rfl hr h
    exact eq_of_valueAt_eq _ ha (hpt T p) hr ((hval T p z ha).trans h.symm)
  obtain ⟨φ₀, hφ₀⟩ := exists_hom_affinePoints (W := P.tot) (Z := Q.tot) pt
    fun {T T'} _ _ _ _ ψ p => by
      let a := p ≫ P.proj
      let z := algHomEquivSpec (Ideal.Quotient.mkₐ k (nilradical T)) ≫ a
      let z' := algHomEquivSpec (reducedMap ψ) ≫ z
      have ha : IsLift z (𝟙 _) a := isLift_self rfl
      have hq : (algHomEquivSpec ψ ≫ p) ≫ P.proj = algHomEquivSpec ψ ≫ a := Category.assoc _ _ _
      have hq' : (algHomEquivSpec ψ ≫ pt T p) ≫ Q.proj = algHomEquivSpec ψ ≫ a := by
        rw [Category.assoc, hpt]
      have ha' : IsLift z' (𝟙 _) (algHomEquivSpec ψ ≫ a) := by
        refine isLift_self ?_
        have e : (reducedMap ψ).comp (Ideal.Quotient.mkₐ k (nilradical T)) =
            (Ideal.Quotient.mkₐ k (nilradical T')).comp ψ := AlgHom.ext fun _ => rfl
        simp only [z', z, ← algHomEquivSpec_comp_assoc, e]
      refine (huni T' _ _ z' _ ha' hq hq' ?_).symm
      refine (μ' ψ z z' rfl).isPullback.hom_ext ?_ ?_
      · rw [Category.assoc, hn, valueAt, valueAt, Category.assoc, hμ', Category.assoc,
          reassoc_of% (hμ ψ z z' rfl ha'), ← Category.assoc _ _ (n T z).hom]
        obtain ⟨h₁, e₁⟩ := valueAt_map (@ε T _ _ z) hτ (hε T z) (g := algHomEquivSpec ψ)
          (ha'.comp_map rfl) ha (by rw [Category.comp_id, Category.id_comp]) _ hq
        obtain ⟨h₂, e₂⟩ := valueAt_map (@ε' T _ _ z) hτ' (hε' T z) (g := algHomEquivSpec ψ)
          (ha'.comp_map rfl) ha (by rw [Category.comp_id, Category.id_comp]) _ hq'
        rw [valueAt] at e₁ e₂
        rw [e₁, e₂]
        have hP : (P.isPullback_pullbackFst a).lift (τ.map _ _ h₁) (algHomEquivSpec ψ)
            (τ.map_proj _ _ _) = algHomEquivSpec ψ ≫
              (P.isPullback_pullbackFst a).lift p (𝟙 _) (Category.id_comp _).symm := by
          apply (P.isPullback_pullbackFst a).hom_ext
          · rw [IsPullback.lift_fst, Category.assoc, IsPullback.lift_fst]
            exact (τ.map_congr rfl hq.symm).trans (τ.map_self _ (.refl _))
          · rw [IsPullback.lift_snd, Category.assoc, IsPullback.lift_snd, Category.comp_id]
        have hQ : (Q.isPullback_pullbackFst a).lift (τ'.map _ _ h₂) (algHomEquivSpec ψ)
            (τ'.map_proj _ _ _) = algHomEquivSpec ψ ≫
              (Q.isPullback_pullbackFst a).lift (pt T p) (𝟙 _)
                (by rw [hpt, Category.id_comp]) := by
          apply (Q.isPullback_pullbackFst a).hom_ext
          · rw [IsPullback.lift_fst, Category.assoc, IsPullback.lift_fst]
            exact (τ'.map_congr rfl hq'.symm).trans (τ'.map_self _ (.refl _))
          · rw [IsPullback.lift_snd, Category.assoc, IsPullback.lift_snd, Category.comp_id]
        rw [hP, hQ, Category.assoc, Category.assoc]
        exact congrArg (algHomEquivSpec ψ ≫ ·) ((hval T p z ha).trans (Category.assoc _ _ _))
      · rw [valueAt_proj, Category.assoc, SchemeTorsor.Hom.hom_proj, valueAt_proj]
  have hproj : φ₀ ≫ Q.proj = P.proj := hom_ext_affinePoints fun T _ _ p => by
    rw [← Category.assoc, hφ₀, hpt]
  let φ : P ⟶ Q :=
    { hom := φ₀
      hom_proj := hproj
      act_hom := hom_ext_affinePoints fun T _ _ w => by
        let a := (w ≫ fst P.tot G) ≫ P.proj
        have ha : IsLift (algHomEquivSpec (Ideal.Quotient.mkₐ k (nilradical T)) ≫ a) (𝟙 _) a :=
          isLift_self rfl
        have hw : w ≫ P.act = lift (w ≫ fst _ _) (w ≫ snd _ _) ≫ P.act := by
          rw [← comp_lift, lift_fst_snd, Category.comp_id]
        rw [← Category.assoc, hφ₀, comp_lift_assoc, ← Category.assoc w (fst _ _) φ₀, hφ₀]
        refine huni T _ _ _ a ha ?_ ?_ ?_
        · rw [Category.assoc, P.act_proj, ← Category.assoc]
        · rw [Category.assoc, Q.act_proj, lift_fst_assoc, hpt]
        · simp only [hw]
          rw [valueAt_act _ ha (pt T (w ≫ fst _ _)) (hpt T _),
            valueAt_act _ ha (w ≫ fst _ _) rfl, hval T _ _ ha]
          refine Eq.trans ?_ (Category.assoc _ _ _).symm
          rw [(n T _).act_hom, comp_lift_assoc, lift_fst_assoc, lift_snd] }
  have hφval : ∀ (T : Type u) [CommRing T] [Algebra k T] z a (ha : IsLift z (𝟙 _) a) p
      (hp : p ≫ P.proj = a),
      valueAt (@ε' T _ _ z) ha (p ≫ φ.hom) (by rw [Category.assoc, φ.hom_proj, hp]) =
        valueAt (@ε T _ _ z) ha p hp ≫ (n T z).hom := by
    rintro T _ _ z _ ha p rfl
    simp only [φ, hφ₀]
    exact hval T p z ha
  refine ⟨φ, ⟨fun T _ _ p b h h' => ?_, hφval⟩, fun φ' hφ' => ?_⟩
  · let z := algHomEquivSpec (Ideal.Quotient.mkₐ k (nilradical T)) ≫ p ≫ P.proj
    have ha : IsLift z (𝟙 _) (p ≫ P.proj) := isLift_self rfl
    have hb : IsLift z (𝟙 _) b := isLift_self (Eq.symm h)
    have hpφ : (p ≫ φ.hom) ≫ Q.proj = p ≫ P.proj := by rw [Category.assoc, φ.hom_proj]
    obtain ⟨h₁, e₁⟩ := valueAt_map (@ε T _ _ z) hτ (hε T z) (g := 𝟙 _) ha hb
      (Category.id_comp _) p rfl
    obtain ⟨h₂, e₂⟩ := valueAt_map (@ε' T _ _ z) hτ' (hε' T z) (g := 𝟙 _) ha hb
      (Category.id_comp _) _ hpφ
    refine eq_of_valueAt_eq (@ε' T _ _ z) hb (τ'.map_proj _ _ _)
      (by rw [Category.assoc, φ.hom_proj, τ.map_proj]) ?_
    rw [hφval T z b hb _ (τ.map_proj _ _ _)]
    have E₁ : valueAt (@ε T _ _ z) hb (τ.map p b h) (τ.map_proj _ _ _) =
        valueAt (@ε T _ _ z) ha p rfl := by
      rw [e₁, valueAt]
      simp only [τ.map_congr (p' := p) rfl (Category.id_comp b) (h := h₁) (h' := h)]
    have E₂ : valueAt (@ε' T _ _ z) hb (τ'.map (p ≫ φ.hom) b h') (τ'.map_proj _ _ _) =
        valueAt (@ε' T _ _ z) ha (p ≫ φ.hom) hpφ := by
      rw [e₂, valueAt]
      simp only [τ'.map_congr (p' := p ≫ φ.hom) rfl (Category.id_comp b) (h := h₂) (h' := h')]
    rw [E₁, E₂, hφval T z _ ha p rfl]
  · refine SchemeTorsor.Hom.ext (hom_ext_affinePoints fun T _ _ p => ?_)
    rw [show p ≫ φ.hom = pt T p from hφ₀ T p]
    exact (huni T p _ _ _ (isLift_self rfl) rfl
      (by rw [Category.assoc, φ'.hom_proj]) (hφ'.2 T _ _ (isLift_self rfl) p rfl)).symm

end DeRhamCrystal
