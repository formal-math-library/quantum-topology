import Canon.Lemmas.FurtherTheory.StolzTeichner.Points
import Canon.Lemmas.FurtherTheory.StolzTeichner.Values

/-!
# Morphisms into superdomains

A morphism from a supermanifold with complex functions to a superdomain is given by the pullbacks of
the coordinates, which are any even functions with values in the domain and any odd functions.

## Main results

* `FurtherTheory.CSManifold.existsUnique_hom`: the coordinate theorem.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace FurtherTheory

namespace CSManifold

section Glue

variable {M : CSManifold.{u}}

theorem exists_algHom {R : Type*} [Ring R] [Algebra ℂ R] {ι : Type u} (U : ι → Opens M.space)
    (α : ∀ i, R →ₐ[ℂ] M.functions (U i))
    (h : ∀ i j r, M.restrict (inf_le_left : U i ⊓ U j ≤ U i) (α i r) =
      M.restrict (inf_le_right : U i ⊓ U j ≤ U j) (α j r)) :
    ∃ β : R →ₐ[ℂ] M.functions (iSup U), ∀ i r, M.restrict (le_iSup U i) (β r) = α i r := by
  choose β hβ hu using fun r => M.glue U (fun i => α i r) fun i j => h i j r
  exact ⟨{
    toFun := β
    map_one' := (hu 1 1 fun i => by rw [map_one, map_one]).symm
    map_mul' := fun r s => (hu _ _ fun i => by rw [map_mul, map_mul, hβ, hβ]).symm
    map_zero' := (hu 0 0 fun i => by rw [map_zero, map_zero]).symm
    map_add' := fun r s => (hu _ _ fun i => by rw [map_add, map_add, hβ, hβ]).symm
    commutes' := fun c => (hu _ _ fun i => by rw [AlgHom.commutes, AlgHom.commutes]).symm },
    fun i r => hβ r i⟩

theorem ext_restrict {ι : Type u} {U : ι → Opens M.space} {a b : M.functions (iSup U)}
    (h : ∀ i, M.restrict (le_iSup U i) a = M.restrict (le_iSup U i) b) : a = b := by
  obtain ⟨c, -, hc⟩ := M.glue U (fun i => M.restrict (le_iSup U i) a) fun i j => by
    rw [M.restrict_restrict, M.restrict_restrict]
  exact (hc a fun _ => rfl).trans (hc b fun i => (h i).symm).symm

end Glue

variable {p q : ℕ} {W : Opens (EuclideanSpace ℝ (Fin p))} {T : CSManifold.{0}}

theorem parity_evenCoord (i : Fin p) :
    ((superDomain p q W).functions ⊤).parity (evenCoord i) = evenCoord i :=
  Subtype.ext (funext fun _ => AlgHom.commutes CliffordAlgebra.involute _)

theorem parity_oddCoord (j : Fin q) :
    ((superDomain p q W).functions ⊤).parity (oddCoord j) = -oddCoord j :=
  Subtype.ext (funext fun _ => CliffordAlgebra.involute_ι _)

/-- The value of an even coordinate at a point is the coordinate of the point. -/
theorem hasValue_evenCoord (x : W) (i : Fin p) :
    (superDomain p q W).HasValue (evenCoord i) x ((x.1 i : ℝ) : ℂ) := fun d hd => by
  let V : Opens W := ⟨{y | ((y.1 i : ℝ) : ℂ) ≠ d}, isOpen_ne.preimage
    (Complex.continuous_ofReal.comp ((EuclideanSpace.proj i :
      EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ).continuous.comp continuous_subtype_val))⟩
  refine ⟨V, le_top, hd.symm, isUnit_of_forall_ne (I := Supermanifold.openImage V) _ ?_⟩
  rintro ⟨_, y, hy, rfl⟩
  change ExteriorAlgebra.algebraMapInv (algebraMap ℂ _ ((y.1 i : ℝ) : ℂ) - algebraMap ℂ _ d) ≠ 0
  rw [map_sub, AlgHom.commutes, AlgHom.commutes]
  exact sub_ne_zero.2 hy

/-- Homomorphisms from the functions on a superdomain which agree on the coordinates are equal. -/
theorem algHom_ext_superDomain {U : Opens T.space} {V : Opens W} {b : T.space → W}
    (hb : ∀ x ∈ U, b x ∈ V) {α α' : (superDomain p q W).functions V →ₐ[ℂ] T.functions U}
    (hv : ∀ i, ∀ x ∈ U, T.HasValue (α ((superDomain p q W).restrict le_top (evenCoord i))) x
      (((b x).1 i : ℝ) : ℂ))
    (he : ∀ i, α ((superDomain p q W).restrict le_top (evenCoord i)) =
      α' ((superDomain p q W).restrict le_top (evenCoord i)))
    (ho : ∀ j, α ((superDomain p q W).restrict le_top (oddCoord j)) =
      α' ((superDomain p q W).restrict le_top (oddCoord j))) : α = α' := by
  refine AlgHom.ext fun a => T.ext_eval fun t x hx hxU => ?_
  refine DFunLike.congr_fun (f := (t.eval hx hxU).comp α) (g := (t.eval hx hxU).comp α')
    (algHom_ext_coords (V := Supermanifold.openImage V) ⟨(b x).1, b x, hb x hxU, rfl⟩ (fun i => ?_)
      (fun i => ?_) fun j => ?_) a
  · exact (hasValue_iff t hx hxU).1 (hv i x hxU)
  · exact congrArg (t.eval hx hxU) (he i)
  · exact congrArg (t.eval hx hxU) (ho j)

/-- Functions on a superdomain can be applied to even functions with values in the domain and odd
functions. -/
theorem exists_algHom_superDomain {X : Fin p → T.functions ⊤} {Θ : Fin q → T.functions ⊤}
    (hX : ∀ i, (T.functions ⊤).parity (X i) = X i) (hΘ : ∀ j, (T.functions ⊤).parity (Θ j) = -Θ j)
    {b : T.space → W} (hb : ∀ i x, T.HasValue (X i) x (((b x).1 i : ℝ) : ℂ)) {V : Opens W}
    {U : Opens T.space} (hU : ∀ x ∈ U, b x ∈ V) :
    ∃ α : (superDomain p q W).functions V →ₐ[ℂ] T.functions U,
      (∀ i, α ((superDomain p q W).restrict le_top (evenCoord i)) = T.restrict le_top (X i)) ∧
        ∀ j, α ((superDomain p q W).restrict le_top (oddCoord j)) = T.restrict le_top (Θ j) := by
  choose t ht using T.locallyTrivial
  let U' : U → Opens T.space := fun x =>
    Supermanifold.chartPreimage (t x).chart ((t x).coords U)
  have hU' : ∀ x, U' x ≤ U := fun x => (t x).preimage_coords_le U
  have hUU : U ≤ iSup U' := fun x hx => Opens.mem_iSup.2
    ⟨⟨x, hx⟩, (t x).mem_preimage_coords (ht x) hx⟩
  have key : ∀ x : U, ∃ α : (superDomain p q W).functions V →ₐ[ℂ] T.functions (U' x),
      (∀ i, α ((superDomain p q W).restrict le_top (evenCoord i)) = T.restrict le_top (X i)) ∧
        ∀ j, α ((superDomain p q W).restrict le_top (oddCoord j)) = T.restrict le_top (Θ j) := by
    intro x
    choose z hz hzU hy using (t x).exists_eval (U := U)
    obtain ⟨Ψ, h₁, h₂, -⟩ := exists_algHom_coords (q := q) (V := Supermanifold.openImage V)
      (X := fun i => (t x).onCoords U (T.restrict le_top (X i)))
      (fun i y => by
        rw [hy, ← (t x).eval_parity, ← (T.restrict _).map_parity, hX])
      (Θ := fun j => (t x).onCoords U (T.restrict le_top (Θ j)))
      (fun j y => by
        rw [hy, ← (t x).eval_parity, ← (T.restrict _).map_parity, hΘ, map_neg, map_neg])
      (fun y => ⟨(b (z y)).1, b (z y), hU _ (hzU y), rfl⟩) (fun i y => by
        rw [hy, (t x).eval_restrict]
        exact (hasValue_iff (U := ⊤) (t x) (hz y) trivial).1 (hb i _))
    refine ⟨((t x).triv _ ((t x).coords_le U)).symm.toAlgHom.comp Ψ, fun i => ?_, fun j => ?_⟩
    · refine (congrArg ((t x).triv _ ((t x).coords_le U)).symm (h₁ i)).trans ?_
      exact (AlgEquiv.symm_apply_apply _ _).trans (T.restrict_restrict _ _ _)
    · refine (congrArg ((t x).triv _ ((t x).coords_le U)).symm (h₂ j)).trans ?_
      exact (AlgEquiv.symm_apply_apply _ _).trans (T.restrict_restrict _ _ _)
  choose α hα₁ hα₂ using key
  obtain ⟨β, hβ⟩ := T.exists_algHom U' α fun x y => DFunLike.congr_fun
    (f := (T.restrict inf_le_left).toAlgHom.comp (α x))
    (g := (T.restrict inf_le_right).toAlgHom.comp (α y))
    (algHom_ext_superDomain (U := U' x ⊓ U' y) (b := b) (fun z hz => hU z (hU' x hz.1))
      (fun i z hz => by
        change T.HasValue (T.restrict _ (α x _)) z _
        rw [hα₁, T.restrict_restrict, hasValue_restrict_iff _ hz]
        exact hb i z)
      (fun i => by
        change T.restrict _ (α x _) = T.restrict _ (α y _)
        rw [hα₁, hα₁, T.restrict_restrict, T.restrict_restrict])
      fun j => by
        change T.restrict _ (α x _) = T.restrict _ (α y _)
        rw [hα₂, hα₂, T.restrict_restrict, T.restrict_restrict])
  refine ⟨(T.restrict hUU).toAlgHom.comp β, fun i => ?_, fun j => ?_⟩
  · have : β ((superDomain p q W).restrict le_top (evenCoord i)) = T.restrict le_top (X i) :=
      T.ext_restrict fun x => by rw [hβ, hα₁, T.restrict_restrict]
    exact (congrArg (T.restrict hUU) this).trans (T.restrict_restrict _ _ _)
  · have : β ((superDomain p q W).restrict le_top (oddCoord j)) = T.restrict le_top (Θ j) :=
      T.ext_restrict fun x => by rw [hβ, hα₂, T.restrict_restrict]
    exact (congrArg (T.restrict hUU) this).trans (T.restrict_restrict _ _ _)

theorem continuous_of_hasValue {X : Fin p → T.functions ⊤} {b : T.space → W}
    (hb : ∀ i x, T.HasValue (X i) x (((b x).1 i : ℝ) : ℂ)) : Continuous b := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  obtain ⟨t, ht⟩ := T.locallyTrivial x
  have h : Continuous fun y : t.domain => b y.1 := by
    refine continuous_induced_rng.2 ((EuclideanSpace.equiv (Fin p) ℝ).symm.continuous.comp
      (f := fun y : t.domain => fun i => (b y.1).1 i) (continuous_pi fun i => ?_))
    have hc : Continuous fun y => ExteriorAlgebra.algebraMapInv ((t.onCoords ⊤ (X i)).1 y) :=
      (applyForm ExteriorAlgebra.algebraMapInv.toLinearMap (t.onCoords ⊤ (X i))).2.continuous
    have hp : Continuous fun y : t.domain => t.point (U := ⊤) y.2 trivial :=
      (continuous_subtype_val.comp t.chart.continuous).subtype_mk _
    refine (Complex.continuous_re.comp (hc.comp hp)).congr fun y => ?_
    exact congrArg Complex.re ((hasValue_iff (U := ⊤) t y.2 trivial).1 (hb i y))
  exact (t.domain.2.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨x, ht⟩)).1 h.continuousAt

/-- A morphism with given pullbacks of some functions exists and is unique as soon as this holds
for homomorphisms on open sets. -/
theorem existsUnique_hom_of_local {T N : CSManifold.{u}} {ι : Type*} {e : ι → N.functions ⊤}
    {X : ι → T.functions ⊤} (hp : ∀ i, (N.functions ⊤).parity (e i) = e i ∧
      (T.functions ⊤).parity (X i) = X i ∨ (N.functions ⊤).parity (e i) = -e i ∧
        (T.functions ⊤).parity (X i) = -X i) (b : C(T.space, N.space))
    (hex : ∀ V : Opens N.space, ∃ α : N.functions V →ₐ[ℂ] T.functions (Opens.comap b V),
      ∀ i, α (N.restrict le_top (e i)) = T.restrict le_top (X i))
    (hext : ∀ V V' : Opens N.space, V ≤ V' →
      ∀ α α' : N.functions V' →ₐ[ℂ] T.functions (Opens.comap b V),
        (∀ i, α (N.restrict le_top (e i)) = T.restrict le_top (X i)) →
          (∀ i, α' (N.restrict le_top (e i)) = T.restrict le_top (X i)) → α = α')
    (hb : ∀ f : Hom T N, (∀ i, f.onGlobal (e i) = X i) → f.toContinuousMap = b) :
    ∃! f : Hom T N, ∀ i, f.onGlobal (e i) = X i := by
  choose α hα using hex
  have hpar : ∀ V a, α V ((N.functions V).parity a) = (T.functions _).parity (α V a) :=
    fun V a => by
    have h := hext V V le_rfl (α V)
      (((flip T).pullback (Opens.comap b V)).toAlgHom.comp
        ((α V).comp ((flip N).pullback V).toAlgHom)) (hα V) fun i => by
      change (T.functions _).parity (α V ((N.functions V).parity _)) = _
      rcases hp i with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · rw [← (N.restrict _).map_parity, h₁, hα, ← (T.restrict _).map_parity, h₂]
      · rw [← (N.restrict _).map_parity, h₁, map_neg, map_neg, hα, map_neg,
          ← (T.restrict _).map_parity, h₂, map_neg, neg_neg]
    refine (DFunLike.congr_fun h _).trans ?_
    change (T.functions _).parity (α V ((N.functions V).parity ((N.functions V).parity a))) = _
    rw [(N.functions V).parity_parity]
  let f : Hom T N :=
    { toContinuousMap := b
      pullback := fun V => { α V with map_parity := hpar V }
      pullback_restrict := fun {V V'} h a => DFunLike.congr_fun
        (hext V V' h ((α V).comp (N.restrict h).toAlgHom)
          ((T.restrict (OrderHomClass.mono (Opens.comap b) h)).toAlgHom.comp (α V'))
          (fun i => by
            change α V (N.restrict h _) = _
            rw [N.restrict_restrict, hα]) fun i => by
            change T.restrict _ (α V' _) = _
            rw [hα, T.restrict_restrict]) a }
  refine ⟨f, fun i => ?_, fun g hg => ?_⟩
  · have := hα ⊤ i
    rw [N.restrict_refl] at this
    change T.restrict _ (α ⊤ (e i)) = X i
    rw [this, T.restrict_restrict, T.restrict_refl]
  · obtain ⟨c, P, hP⟩ := g
    obtain rfl : c = b := hb _ hg
    refine Hom.ext rfl (heq_of_eq (funext fun V => ComplexSuperalgebra.Hom.ext (funext
      (DFunLike.congr_fun (hext V V le_rfl (P V).toAlgHom (α V) (fun i => ?_) (hα V))))))
    rw [hP, ← hg i]
    exact (T.restrict_restrict _ _ _).symm

/-- **The coordinate theorem**: a morphism into a superdomain is given by the pullbacks of the
coordinates, which are any even functions with values in the domain and any odd functions. -/
theorem existsUnique_hom (T : CSManifold.{0}) (X : Fin p → T.functions ⊤)
    (Θ : Fin q → T.functions ⊤) (hX : ∀ i, (T.functions ⊤).parity (X i) = X i)
    (hΘ : ∀ j, (T.functions ⊤).parity (Θ j) = -Θ j)
    (hW : ∀ x, ∃ b ∈ W, ∀ i, T.HasValue (X i) x ((b i : ℝ) : ℂ)) :
    ∃! f : Hom T (superDomain p q W), (∀ i, f.onGlobal (evenCoord i) = X i) ∧
      ∀ j, f.onGlobal (oddCoord j) = Θ j := by
  choose b' hbW hb' using hW
  let b : C(T.space, W) := ⟨fun x => ⟨b' x, hbW x⟩, continuous_of_hasValue fun i x => hb' x i⟩
  have hb : ∀ i x, T.HasValue (X i) x (((b x).1 i : ℝ) : ℂ) := fun i x => hb' x i
  have := existsUnique_hom_of_local (T := T) (N := superDomain p q W)
    (e := Sum.elim evenCoord oddCoord) (X := Sum.elim X Θ) (by
      rintro (i | j)
      · exact .inl ⟨parity_evenCoord i, hX i⟩
      · exact .inr ⟨parity_oddCoord j, hΘ j⟩) b (fun V => by
      obtain ⟨α, h₁, h₂⟩ := exists_algHom_superDomain hX hΘ hb (V := V) (U := Opens.comap b V)
        fun x hx => hx
      exact ⟨α, by rintro (i | j); exacts [h₁ i, h₂ j]⟩) (fun V V' h α α' hα hα' => by
      refine algHom_ext_superDomain (b := b) (fun x hx => h hx) (fun i x hx => ?_)
        (fun i => (hα (.inl i)).trans (hα' (.inl i)).symm)
        fun j => (hα (.inr j)).trans (hα' (.inr j)).symm
      exact (hα (.inl i)) ▸ (hasValue_restrict_iff _ hx).2 (hb i x)) fun f hf => by
      refine ContinuousMap.ext fun x => Subtype.ext (WithLp.ofLp_injective 2 (funext fun i => ?_))
      have h := hb i x
      rw [show X i = _ from (hf (.inl i)).symm] at h
      exact Complex.ofReal_injective (((hasValue_evenCoord (q := q) (f x) i).pullback f).unique
        (U := Opens.comap f.toContinuousMap ⊤) trivial
          ((hasValue_restrict_iff (U' := ⊤) _ trivial).1 h))
  simpa only [Sum.forall, Sum.elim_inl, Sum.elim_inr] using this

end CSManifold

end FurtherTheory
