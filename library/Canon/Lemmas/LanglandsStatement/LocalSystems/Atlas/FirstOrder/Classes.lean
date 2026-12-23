/-
First order deformations of connections on two charts.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Deformation.Classification
import Canon.Lemmas.LanglandsStatement.LocalSystems.Atlas.FirstOrder.Lifts

/-!
# First order classes of connections on two charts

Let `q : E → D` be a lift of a family of torsors along a square-zero surjection `f : R' → R` of
the parameters, with a section over a section of `f`, and let `ψ'` complete the scaled Čech map of
`E`.  Then every lift of the restriction to the overlap of a connection of `D` is, up to
isomorphism over `D`, given by a scaled Čech difference of rows on the charts plus `ψ' m`, all
vanishing over `R`.  If the class of `ψ' m` is such a difference up to the derivative of a form
`ε`, the family glued from the charts by `ε` carries connections with difference moved by `m`.

## Main results

* `HopfAlgebra.AffineTorsor.Hom.IsRestriction.exists_extend`: isomorphisms of lifts restrict.
* `ClassicalLanglands.BunG.TwoChartTorsor.exists_sectionLift`: lifts with sections exist.
* `ClassicalLanglands.BunG.TwoChartTorsor.Hom.exists_overlap_class`: every class on the overlap.
* `ClassicalLanglands.BunG.TwoChartTorsor.AdjustedConnections.exists_glue`: the glued family.
-/

noncomputable section

open TensorProduct RightComodule RightComodule.IsAlgebraCoaction
open HopfAlgebra (AffineTorsor PointDerivation adjointCoact antipode)
open ClassicalLanglands.Picard (TwoChartCurve)
open LanglandsStatement.ProjectiveLine (baseDerivation)

universe u

namespace HopfAlgebra.AffineTorsor.Hom

variable {k H B B' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  [CommRing B'] [Algebra k B'] {ψ : B →ₐ[k] B'} {E E' : AffineTorsor k H B}
  {E₂ E₂' : AffineTorsor k H B'}

/-- An isomorphism of torsors with connection restricts. -/
theorem IsRestriction.exists_extend {f : Hom (AlgHom.id k B) E E'} {δ : Derivation k E.A E.A}
    {δ' : Derivation k E'.A E'.A} (hf : f.IsRestriction 1 δ δ') (g : Hom ψ E E₂)
    (g' : Hom ψ E' E₂') {D₂ : Derivation k B' B'} {e : B'} {δ₂ : Derivation k E₂.A E₂.A}
    {δ₂' : Derivation k E₂'.A E₂'.A} (h₂ : E₂.IsConnectionOver D₂ δ₂)
    (h₂' : E₂'.IsConnectionOver D₂ δ₂') (hg : g.IsRestriction e δ δ₂)
    (hg' : g'.IsRestriction e δ' δ₂') :
    ∃ f' : Hom (AlgHom.id k B') E₂ E₂',
      (∀ a, f'.toAlgHom (g.toAlgHom a) = g'.toAlgHom (f.toAlgHom a)) ∧
        f'.IsRestriction 1 δ₂ δ₂' :=
  ⟨_, g.extend_apply (χ := AlgHom.id k B') (χ' := ψ) (fun _ ↦ rfl) (g'.comp f fun _ ↦ rfl),
    IsRestriction.extend (g.extend_apply (fun _ ↦ rfl) (g'.comp f fun _ ↦ rfl)) h₂ h₂' hg hg' hf⟩

end HopfAlgebra.AffineTorsor.Hom

namespace ClassicalLanglands.BunG.TwoChartTorsor

attribute [local instance] AffineTorsor.rowsModule

variable {k H R R' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  [CommRing R'] [Algebra k R'] {C : TwoChartCurve k} {f : R' →ₐ[k] R}
  {D : TwoChartTorsor H C R}

variable (D) in
/-- A section of the parameters gives a lift with a section. -/
theorem exists_sectionLift {s : R →ₐ[k] R'} (hfs : ∀ r, f (s r) = r) :
    ∃ (E : TwoChartTorsor H C R') (hs : Hom s D E) (q : Hom f E D),
      (∀ a, q.map₀ (hs.map₀ a) = a) ∧ (∀ a, q.map₁ (hs.map₁ a) = a) ∧
        ∀ a, q.map (hs.map a) = a := by
  obtain ⟨E, ⟨hs⟩⟩ := exists_hom (T := D) (f := s)
  obtain ⟨q, ⟨h₀, h₁, h₂⟩, -⟩ := hs.existsUnique_factor (χ := f) (χ' := AlgHom.id k R)
    (fun r ↦ (hfs r).symm) (Hom.id D)
  exact ⟨E, hs, q, DFunLike.congr_fun h₀, DFunLike.congr_fun h₁, DFunLike.congr_fun h₂⟩

variable {F : C.CoordinateFields} {E : TwoChartTorsor H C R'} {n : ℕ} {d : Fin n → Fin n → H}
  {b : Module.Basis (Fin n) k (PointDerivation k H)} [Algebra.FiniteType k H]
  {hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j} {a : ℕ}
  {ψ : (Fin a → R) →ₗ[R] D.P.rows fun i l ↦ antipode k (d l i)}
  {ψ' : (Fin a → R') →ₗ[R'] E.P.rows fun i l ↦ antipode k (d l i)} {q : Hom f E D}

variable (hb) in
/-- **Every class on the overlap comes from the completion and the charts.** -/
theorem Hom.exists_overlap_class [Algebra.Smooth k H] {μ : H →ₗ[k] k}
    (hμ : IsNormalizedIntegral μ) (hf : Function.Surjective f)
    (sq : RingHom.ker f.toRingHom ^ 2 = ⊥) {s : R →ₐ[k] R'} (hfs : ∀ r, f (s r) = r)
    (hs : Hom s D E) (hsec₀ : ∀ a, q.map₀ (hs.map₀ a) = a) (hsec₁ : ∀ a, q.map₁ (hs.map₁ a) = a)
    (hψs : ∀ w, ψ' (fun i ↦ s (w i)) = hs.homOverlap.mapRows (ψ w))
    (hψq : ∀ w, q.homOverlap.mapRows (ψ' w) = ψ (fun i ↦ f (w i)))
    (hψ' : Function.Surjective
      ((E.scaledCech (fun i l ↦ antipode k (d l i)) F.g).coprod ψ'))
    {δ : Derivation k E.P.A E.P.A} (hδ : E.P.IsConnectionOver (baseDerivation R' F.D) δ)
    {δ₀ : Derivation k D.P.A D.P.A} (hq : q.homOverlap.IsRestriction 1 δ δ₀)
    {E' : AffineTorsor k H (R' ⊗[k] C.A)}
    (q' : AffineTorsor.Hom (Algebra.TensorProduct.map f (AlgHom.id k C.A)) E' D.P)
    {δ' : Derivation k E'.A E'.A} (hδ' : E'.IsConnectionOver (baseDerivation R' F.D) δ')
    (hq' : q'.IsRestriction 1 δ' δ₀) :
    ∃ (v : E.P₀.rows (fun i l ↦ antipode k (d l i)) × E.P₁.rows (fun i l ↦ antipode k (d l i)))
      (m : Fin a → R'), q.mapPair v = 0 ∧ (∀ i, f (m i) = 0) ∧
      ∃ e : AffineTorsor.Hom (AlgHom.id k (R' ⊗[k] C.A)) E.P E',
        (∀ x, q'.toAlgHom (e.toAlgHom x) = q.map x) ∧
          e.IsRestriction 1 (δ + E.P.rowDerivation hb
            (E.scaledCech (fun i l ↦ antipode k (d l i)) F.g v + ψ' m)) δ' := by
  obtain ⟨ω, e, he, hr⟩ := hδ.exists_form_lift hμ (surjective_map_id hf _) (ker_map_id_sq hf sq _)
    hq q' hδ' hq'
  obtain ⟨r, hr', hr₀⟩ := AffineTorsor.exists_row_of_form hb q.homOverlap ω
  obtain ⟨⟨v, w⟩, hvw⟩ := hψ' r
  have hv : q.mapPair (hs.mapPair (q.mapPair v)) = q.mapPair v :=
    Prod.ext (Subtype.ext (funext fun _ ↦ hsec₀ _)) (Subtype.ext (funext fun _ ↦ hsec₁ _))
  refine ⟨v - hs.mapPair (q.mapPair v), w - fun i ↦ s (f (w i)), by rw [map_sub, hv, sub_self],
    fun i ↦ by simp [hfs], e, he, ?_⟩
  have hz : E.scaledCech (fun i l ↦ antipode k (d l i)) F.g (hs.mapPair (q.mapPair v)) +
      ψ' (fun i ↦ s (f (w i))) = 0 := by
    rw [hs.scaledCech_mapPair, q.scaledCech_mapPair, hψs, ← hψq, ← map_add, ← map_add,
      show E.scaledCech (fun i l ↦ antipode k (d l i)) F.g v + ψ' w = r from hvw, hr₀, map_zero]
  rw [map_sub (E.scaledCech _ F.g), map_sub ψ', sub_add_sub_comm, hz, sub_zero,
    show E.scaledCech (fun i l ↦ antipode k (d l i)) F.g v + ψ' w = r from hvw, hr']
  exact hr

/-- **The glued family.** If `ψ' m` is the scaled Čech difference of rows on the charts up to the
derivative of a form `ε`, the charts glued by `ε` carry the connections changed by the rows, with
difference moved by `m`. -/
theorem AdjustedConnections.exists_glue (A' : AdjustedConnections F E hb ψ')
    (hq : q.IsSquareZero) {δ₁ : Derivation k D.P.A D.P.A}
    (hres : q.homOverlap.IsRestriction 1 A'.res₁ δ₁)
    (v₀ : E.P₀.rows fun i l ↦ antipode k (d l i)) (v₁ : E.P₁.rows fun i l ↦ antipode k (d l i))
    (hv₁ : q.hom₁.mapRows v₁ = 0) (m : Fin a → R')
    (ε : adjointForms E.P.coaction q.homOverlap.ker)
    (hm : E.P.rowDerivation hb (ψ' m) =
      E.P.rowDerivation hb (E.scaledCech (fun i l ↦ antipode k (d l i)) F.g (v₀, v₁)) +
        AffineTorsor.formDerivation (AffineTorsor.formDerivative
          A'.isConnection_res₁.isEquivariant hres.apply_mem_ker ε)) :
    ∃ (q' : Hom f ⟨E.P₀, E.P₁, E.P, E.ι₀, E.ι₁.twist hq.sq ε⟩ D)
      (A'' : AdjustedConnections F
        (⟨E.P₀, E.P₁, E.P, E.ι₀, E.ι₁.twist hq.sq ε⟩ : TwoChartTorsor H C R') hb ψ'),
      q'.map₀ = q.map₀ ∧ q'.map₁ = q.map₁ ∧ q'.map = q.map ∧
        A''.conn₀ = A'.conn₀ + E.P₀.rowDerivation hb v₀ ∧
        A''.conn₁ = A'.conn₁ + E.P₁.rowDerivation hb v₁ ∧ A''.shift = A'.shift + m := by
  let q' : Hom f ⟨E.P₀, E.P₁, E.P, E.ι₀, E.ι₁.twist hq.sq ε⟩ D :=
    ⟨q.map₀, q.map₁, q.map, q.map_algebraMap₀, q.map_algebraMap₁, q.map_algebraMap,
      q.isEquivariant₀, q.isEquivariant₁, q.isEquivariant, q.comm₀,
      AlgHom.ext fun x ↦
        ((RingHom.sub_mem_ker_iff _).1 (E.ι₁.twist_apply_sub_mem hq.sq ε x)).trans (q.map_ι₁ x)⟩
  obtain ⟨ω, hω⟩ := AffineTorsor.exists_form_of_row hb q.homOverlap (E.ι₁.mapRows v₁) (Subtype.ext
    (funext fun j ↦ (q.map_ι₁ _).trans ((congrArg D.ι₁.toAlgHom
      (congrFun (congrArg Subtype.val hv₁) j)).trans (map_zero _))))
  let η := AffineTorsor.formDerivative A'.isConnection_res₁.isEquivariant hres.apply_mem_ker ε
  let ρ₁ := A'.res₁ + AffineTorsor.formDerivation (ω - η)
  have htw : ∀ x, ρ₁ (((AffineTorsor.Hom.id E.P).twist hq.sq ε).toAlgHom x) =
      ((AffineTorsor.Hom.id E.P).twist hq.sq ε).toAlgHom
        ((A'.res₁ + AffineTorsor.formDerivation ω) x) :=
    (AffineTorsor.twist_comm_iff hq.sq A'.isConnection_res₁.isEquivariant hres.apply_mem_ker
      ω (ω - η) ε).2 (sub_sub_cancel ω η)
  have hr₁ : (E.ι₁.twist hq.sq ε).IsRestriction 1 (A'.conn₁ + E.P₁.rowDerivation hb v₁) ρ₁ :=
    fun x ↦ by
      have h := (isRestriction_add₁ hb A'.isRestriction₁ v₁) x
      rw [map_one, one_mul] at h
      rw [map_one, one_mul, ← E.ι₁.id_twist_apply hq.sq ε x,
        ← E.ι₁.id_twist_apply hq.sq ε ((A'.conn₁ + E.P₁.rowDerivation hb v₁) x), htw, ← h, hω]
  refine ⟨q', {
    conn₀ := A'.conn₀ + E.P₀.rowDerivation hb v₀
    conn₁ := A'.conn₁ + E.P₁.rowDerivation hb v₁
    res₀ := A'.res₀ + E.P.rowDerivation hb (((1 : R') ⊗ₜ[k] (F.g : C.A)) • E.ι₀.mapRows v₀)
    res₁ := ρ₁
    shift := A'.shift + m
    isConnection₀ := A'.isConnection₀.add_row hb _
    isConnection₁ := A'.isConnection₁.add_row hb _
    isConnection_res₀ := A'.isConnection_res₀.add_row hb _
    isConnection_res₁ := A'.isConnection_res₁.add_form _
    isRestriction₀ := isRestriction_add₀ hb A'.isRestriction₀ v₀
    isRestriction₁ := hr₁
    res₀_eq := ?_ }, rfl, rfl, rfl, rfl, rfl, rfl⟩
  show _ = A'.res₁ + AffineTorsor.formDerivation (ω - η) + E.P.rowDerivation hb (ψ' (A'.shift + m))
  have hη : AffineTorsor.formDerivation (ω - η) =
      AffineTorsor.formDerivation ω - AffineTorsor.formDerivation η :=
    map_sub AffineTorsor.formDerivation ω η
  rw [A'.res₀_eq, map_add ψ', map_add (E.P.rowDerivation hb), hm, hη, hω, scaledCech_apply,
    val_overlapUnit, map_sub (E.P.rowDerivation hb)]
  abel

end ClassicalLanglands.BunG.TwoChartTorsor

end
