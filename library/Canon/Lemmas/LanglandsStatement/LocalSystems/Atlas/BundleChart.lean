/-
One affine chart of the stack of bundles through all bundles with connection.
-/
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.ReductiveModel
import Canon.Lemmas.ClassicalLanglands.BunG.Atlas.Lifting
import Canon.Lemmas.ClassicalLanglands.BunG.Charts.RealisationCohomology
import Canon.Lemmas.ClassicalLanglands.BunG.PointsDescend.Family
import Canon.Lemmas.ClassicalLanglands.BunG.Universal.Exists
import Canon.Lemmas.ClassicalLanglands.BunG.Universal.GramDet
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Multiplicative.Curve
import Canon.Lemmas.LanglandsStatement.LocalSystems.Atlas.ConnectionDescent
import Canon.Lemmas.LanglandsStatement.LocalSystems.ConnectionFamily

/-!
# An affine chart through all bundles with connection

For a reductive group in characteristic zero there is a smooth affine scheme with a bundle on the
curve times it whose map to the stack of bundles is affine and smooth and meets every bundle
that has a connection over a field extension: such a bundle and its connection come from a
parameter ring of finite type, at whose rational points there are connections, so it has a frame
at one twist that serves for all.

## Main results

* `LanglandsStatement.exists_family_connection_points`
* `LanglandsStatement.exists_forall_localSystem_frame`
* `LanglandsStatement.exists_bundleChart`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
open ReducedPoints Function
open AlgebraicGeometry.Scheme.diagonalNeighbourhood (firstOver firstFst firstSnd)
open ClassicalLanglands ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCover)

namespace LanglandsStatement

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

omit [CharZero k] in
/-- At a rational point `x` of the subalgebra `T` a family on `S₀` whose inverse images at close
points are identified over `T` gives a bundle with connection on the curve. -/
theorem exists_connection_at_point {C : TwoChartCover X.hom} {L : CommAlgCat.{u} k}
    {S₀ T : FGSubalgebra L} (hT : S₀ ≤ T) {T₀ : TwoChartTorsor H C.toTwoChartCurve S₀.1}
    (M₀ : Model T₀)
    (ε : (M₀.E.pullback (firstSnd X ▷ _)).pullback
        (firstOver X ◁ (algSpec (CommRingCat.of k)).map ((diagram L).map (homOfLE hT)).op) ≅
      (M₀.E.pullback (firstFst X ▷ _)).pullback
        (firstOver X ◁ (algSpec (CommRingCat.of k)).map ((diagram L).map (homOfLE hT)).op))
    {TT : TwoChartTorsor H C.toTwoChartCurve T.1}
    (hTT : TwoChartTorsor.Hom (Subalgebra.inclusion (Subtype.coe_le_coe.mpr hT)) T₀ TT)
    (x : T.1 →ₐ[k] k) :
    ∃ (P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) X) (_ : P.Connection)
      (T' : TwoChartTorsor H C.toTwoChartCurve k) (q₀ : _) (q₁ : _),
      IsRealisation (P.pullback (fst X ((Spec (.of k)).asOver (Spec (.of k))))) T' q₀ q₁ ∧
        Nonempty (TwoChartTorsor.Hom x TT T') := by
  let K := (Spec (.of k)).asOver (Spec (.of k))
  have : IsIso (fst X K) := IsRealisation.isIso_fst_point
  have : IsIso (toUnit K) := by
    have : IsIso K.hom := by
      show IsIso (Spec.map (CommRingCat.ofHom (algebraMap k k)))
      rw [show CommRingCat.ofHom (algebraMap k k) = 𝟙 _ from rfl, Spec.map_id]
      infer_instance
    have : IsIso ((Over.forget _).map (toUnit K)) := by
      have e : (toUnit K).left = K.hom := by simp
      change IsIso (toUnit K).left
      rw [e]
      infer_instance
    exact isIso_of_reflects_iso _ (Over.forget _)
  let t := (algSpec (CommRingCat.of k)).map ((diagram L).map (homOfLE hT)).op
  let j : X ⟶ X ⊗ (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k S₀.1)) :=
    CategoryTheory.inv (fst X K) ≫ X ◁ (algHomEquivSpec x ≫ t)
  obtain ⟨Conn⟩ := SchemeTorsor.nonempty_connection_pullback_point (K := K) t (E := M₀.E) ε
    (algHomEquivSpec x)
  obtain ⟨T', q₀, q₁, hreal⟩ := exists_isRealisation_family C ((M₀.E.pullback j).pullback (fst X K))
  let M' : Model T' := ⟨_, q₀, q₁, hreal⟩
  let v : M'.obj ⟶ M₀.obj :=
    { base := algHomEquivSpec x ≫ t
      map := (SchemeTorsor.MapOver.ofPullback (M₀.E.pullback j) (fst X K)).compOver
        (SchemeTorsor.MapOver.ofPullback M₀.E j) (IsIso.hom_inv_id_assoc _ _) }
  obtain ⟨f, φ, hφ⟩ := M₀.exists_map M' v
  obtain rfl : f = x.comp (Subalgebra.inclusion (Subtype.coe_le_coe.mpr hT)) :=
    algHomEquivSpec.injective <| by
    rw [algHomEquivSpec_comp]
    exact (congrArg Bun.Hom.base hφ).trans (congrArg (algHomEquivSpec x ≫ ·)
      (Over.OverMorphism.ext rfl))
  obtain ⟨hx, -⟩ := hTT.exists_factor rfl φ
  exact ⟨_, Conn, T', q₀, q₁, hreal, ⟨hx⟩⟩

omit [CharZero k] in
/-- **A bundle with connection over an algebra comes from a family over a subalgebra of finite
type with connections at the rational points.** -/
theorem exists_family_connection_points (C : TwoChartCover X.hom) {n : ℕ}
    {c : Fin n → Fin n → H} (hc : FDComod.IsComatrix (k := k) c)
    {μ : H →ₗ[k] k} (hμ : RightComodule.IsNormalizedIntegral μ)
    (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) = ⊤)
    {L : CommAlgCat.{u} k} {E : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
      (X ⊗ (algSpec (CommRingCat.of k)).obj (op L))} (Conn : E.ConnectionAlongFst) :
    ∃ (TL : TwoChartTorsor H C.toTwoChartCurve L) (ML : Model TL)
      (_ : (⟨(Spec (.of L)).asOver (Spec (.of k)), E⟩ :
        Bun X ((Spec (.of H)).asOver (Spec (.of k)))) ⟶ ML.obj)
      (S : FGSubalgebra L) (TS : TwoChartTorsor H C.toTwoChartCurve S.1)
      (_ : TwoChartTorsor.Hom S.1.val TS TL),
      ∀ x : S.1 →ₐ[k] k, ∃ (P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) X)
        (_ : P.Connection) (T' : TwoChartTorsor H C.toTwoChartCurve k) (q₀ : _) (q₁ : _),
        IsRealisation (P.pullback (fst X ((Spec (.of k)).asOver (Spec (.of k))))) T' q₀ q₁ ∧
          Nonempty (TwoChartTorsor.Hom x TS T') := by
  let G := (Spec (.of H)).asOver (Spec (.of k))
  have : IsAffineHom G.hom := inferInstanceAs (IsAffineHom (Spec.map _))
  let p := (Bun.toBase : Bun X G ⥤ _)
  have hp : p.IsStackInGroupoids _ := isStackInGroupoids_spec
  let zA : Bun X G := ⟨(Spec (.of L)).asOver (Spec (.of k)), E⟩
  -- the bundle and its connection over a subalgebra of finite type
  obtain ⟨TL, ML, u, hu⟩ := exists_model_hom C zA (R := L) (𝟙 _)
  have : IsIso (p.map u) := by
    change IsIso u.base
    rw [hu]
    infer_instance
  have := Functor.IsFiberedInGroupoids.isIso_of_isIso_map (p := p) u
  obtain ⟨S, T₀, hS, ⟨h₀⟩⟩ := TL.exists_descend hc hμ htop
  obtain ⟨M₀⟩ := nonempty_model T₀
  let w := CategoryTheory.inv u ≫ M₀.map ML h₀
  have hw : w.base = algHomEquivSpec S.val := by
    have h₁ : (CategoryTheory.inv u).base ≫ u.base = 𝟙 _ :=
      congrArg Bun.Hom.base (IsIso.inv_hom_id u)
    rw [hu] at h₁
    change (CategoryTheory.inv u).base ≫ _ = _
    rw [show (CategoryTheory.inv u).base = 𝟙 _ by simpa using h₁]
    exact Category.id_comp _
  let S₀ : FGSubalgebra L := ⟨S, hS⟩
  let mS : SchemeTorsor.MapOver
      (X ◁ (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom S₀.1.val).op)
      E M₀.E :=
    ⟨w.map.hom, by
      have e : (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom S₀.1.val).op = w.base :=
        (Over.OverMorphism.ext rfl).trans hw.symm
      rw [e]
      exact w.map.isPullback, w.map.act_hom⟩
  obtain ⟨T, hT, ⟨ε⟩⟩ := Conn.exists_subalgebra_iso (S₀ := S₀) mS
  let ι : S →ₐ[k] T.1 := Subalgebra.inclusion (Subtype.coe_le_coe.mpr hT)
  obtain ⟨TT, ⟨hTT⟩⟩ := T₀.exists_hom ι
  obtain ⟨hTL, -⟩ := hTT.exists_factor (χ := T.1.val) (χ' := S.val) rfl h₀
  exact ⟨TL, ML, CategoryTheory.inv u, T, TT, hTL, exists_connection_at_point hT M₀ ε hTT⟩

/-- **Bundles with connection over all fields have frames at one twist.** -/
theorem exists_forall_localSystem_frame (C : TwoChartCover X.hom) {n : ℕ}
    {c : Fin n → Fin n → H} (hc : FDComod.IsComatrix (k := k) c) (hdet : (Matrix.of c).det = 1)
    {μ : H →ₗ[k] k} (hμ : RightComodule.IsNormalizedIntegral μ)
    (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) = ⊤) :
    ∃ (m : ℤ) (a : ℕ), ∀ (L : CommAlgCat.{u} k)
      (E : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
        (X ⊗ (algSpec (CommRingCat.of k)).obj (op L))), E.ConnectionAlongFst → IsField L →
      ∃ (T : TwoChartTorsor H C.toTwoChartCurve L) (M : Model T)
        (_ : (⟨(Spec (.of L)).asOver (Spec (.of k)), E⟩ :
          Bun X ((Spec (.of H)).asOver (Spec (.of k)))) ⟶ M.obj)
        (w : Fin a → T.P₀.rows c × T.P₁.rows c),
        Surjective (T.cech c (m - 1)) ∧ T.IsFrame c m w := by
  obtain ⟨m, a, b, hfr⟩ := exists_forall_frames_of_connection C hc hdet
  refine ⟨m, a, fun L E Conn hL ↦ ?_⟩
  obtain ⟨TL, ML, u, T, TT, hTL, hpts⟩ :=
    exists_family_connection_points C hc hμ htop Conn
  have : Algebra.FiniteType k T.1 := (Subalgebra.fg_iff_finiteType _).mp T.2
  have : IsDomain L := hL.isDomain
  obtain ⟨g, hg, hgood⟩ := hfr T.1 TT hpts (⊥ : Ideal T.1)
  have hu' : IsUnit (T.1.val g) := by
    have hne : (g : L) ≠ 0 := fun h ↦ hg (Ideal.mem_bot.2 (Subtype.ext h))
    obtain ⟨y, hy⟩ := hL.mul_inv_cancel hne
    exact IsUnit.of_mul_eq_one _ hy
  obtain ⟨hs, ⟨w', hw'⟩, -⟩ := hgood L T.1.val TL hTL hu'
  exact ⟨TL, ML, u, w', hs, hw'⟩

/-- **The chart of bundles for local systems**: a smooth affine scheme with a bundle that is
affine and smooth over the stack of bundles, is met by every bundle with connection over a field,
and so lifts maps of bundles along nilpotent thickenings. -/
theorem exists_bundleChart (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom]
    (hG : HopfAlgebra.IsReductive k (A := H)) [ConnectedSpace (PrimeSpectrum H)] :
    ∃ (R : Type u) (_ : CommRing R) (_ : Algebra k R) (_ : Algebra.Smooth k R)
      (P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
        (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))),
      let z : Bun X ((Spec (.of H)).asOver (Spec (.of k))) :=
        ⟨(Spec (.of R)).asOver (Spec (.of k)), P⟩
      Bun.toBase.IsSchematicAt (@IsAffineHom ⊓ @Smooth) z ∧
      (∀ A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))),
        IsField A.toBunPoint.algebra →
        Nonempty ((⟨(Spec (.of A.toBunPoint.algebra)).asOver (Spec (.of k)),
          A.toBunPoint.torsor⟩ : Bun X ((Spec (.of H)).asOver (Spec (.of k)))) ⟶ z)) ∧
      ∀ {T T₀ : Type u} [CommRing T] [Algebra k T] [CommRing T₀] [Algebra k T₀]
        (g : T →ₐ[k] T₀), Surjective g → IsNilpotent (RingHom.ker g) →
        ∀ {Q : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
            (X ⊗ (Spec (.of T)).asOver (Spec (.of k)))}
          {Q₀ : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
            (X ⊗ (Spec (.of T₀)).asOver (Spec (.of k)))}
          (r : (⟨_, Q₀⟩ : Bun X ((Spec (.of H)).asOver (Spec (.of k)))) ⟶ ⟨_, Q⟩),
          r.base = algHomEquivSpec g →
          ∀ f₀ : (⟨_, Q₀⟩ : Bun X ((Spec (.of H)).asOver (Spec (.of k)))) ⟶ z,
            ∃ f : (⟨_, Q⟩ : Bun X ((Spec (.of H)).asOver (Spec (.of k)))) ⟶ z, r ≫ f = f₀ := by
  have : Algebra.Smooth k H := hG.1
  obtain ⟨μ, hμ⟩ := hG.exists_isNormalizedIntegral
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  obtain ⟨N, c, σ, hc, hσ, hdet, htop⟩ := HopfAlgebra.exists_isSelfPairing_det_eq_one k H
  obtain ⟨m, a, hfr⟩ := exists_forall_localSystem_frame C hc hdet hμ htop
  obtain ⟨F, hF⟩ := exists_universalFrames (C := C.toTwoChartCurve) hσ hc hμ htop m a
  obtain ⟨M, R, _, _, _, P, hz, hM⟩ := exists_affine_union_universalFrames hμ hc F
  refine ⟨R, inferInstance, inferInstance, inferInstance, P, hz, fun A hL ↦ ?_,
    fun g hg hg' _ _ r hr f₀ ↦ exists_lift_of_isSchematicAt hz g hg hg' r hr f₀⟩
  obtain ⟨T, MT, u, w, hs, hw⟩ := hfr _ _ A.connection hL
  obtain ⟨g, hg, hcov⟩ := F.cover _ T w hs hw
  have := hL.isDomain
  obtain ⟨i, hi⟩ : ∃ i, g i ≠ 0 := by
    by_contra! h
    refine one_ne_zero (α := A.toBunPoint.algebra) (Ideal.mem_bot.1 ?_)
    exact (hg ▸ Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact Ideal.mem_bot.2 (h i)) :
      ⊤ ≤ (⊥ : Ideal A.toBunPoint.algebra)) Submodule.mem_top
  obtain ⟨y, hy⟩ := hL.mul_inv_cancel hi
  obtain ⟨ψ, h', -⟩ := (hcov i _ (AlgHom.id k _) T (TwoChartTorsor.Hom.id T)).1
    (IsUnit.of_mul_eq_one _ hy)
  obtain ⟨e⟩ := hM i
  exact ⟨u ≫ (M i).map MT h' ≫ e⟩

end LanglandsStatement
