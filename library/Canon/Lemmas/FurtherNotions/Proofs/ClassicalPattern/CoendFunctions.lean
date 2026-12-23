/-
The coend algebra of the representations of a reductive group is its coordinate ring.
-/
import Canon.Lemmas.FurtherNotions.Proofs.ClassicalPattern.CoendMap
import Canon.Lemmas.QuantumGroup.ClassicalRepCategory.Compact

/-!
# The coend of `Rep(G)` and the functions on `G`

The coend of the representations of a connected reductive group `G` is `O(G)`: a vector of the coend
comes from a finite-dimensional space of functions on `G`, stable under translation, and is
determined by its function.

## Main definitions and results

* `FurtherNotions.ClassicalPattern.coendFunction`: the function of a vector of the coend.
* `FurtherNotions.ClassicalPattern.bijective_coendFunction`.
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup AffineGroup
open QuantumGroup.ReductiveDatum.envelopingAlgebra
open ChainFactorization ChainFactorization.ClassicalCharacterVariety ShortProofs.GoodLocus

noncomputable section

namespace FurtherNotions.ClassicalPattern

-- the module structures of `O(G)` agree only after unfolding its ring structure
set_option backward.isDefEq.respectTransparency false

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ}

variable (G) in
/-- The regular representation of `G`, on its functions. -/
def regularObject : ClassicalRep G ℂ where
  V := ClassicalFunctions G
  ρ := translate G
  locallyFinite f := by
    obtain ⟨W, hf, hW, hWs⟩ := (RightComodule.self ℂ (ClassicalFunctions G)).exists_finite_stable f
    exact ⟨W, hf, hW, (isStable_iff_forall_translate G W).1 hWs⟩
  iSup_weightSpace := iSup_weightSpace_translate G

/-- A functional vanishes if the vector of the dual that it comes from does. -/
theorem dualFunctional_injective (V : ClassicalRep G ℂ) [HasRightDual V] :
    Function.Injective (dualFunctional V) := by
  let D : ClassicalRep G ℂ := Vᘁ
  refine (injective_iff_map_eq_zero _).2 fun (φ : D.V) hφ => ?_
  have h := LinearMap.congr_fun (congrArg Subtype.val (ExactPairing.coevaluation_evaluation V D))
    (φ ⊗ₜ (1 : ℂ))
  have h1 : ((α_ D V D).inv ≫ ε_ V D ▷ D).1 ∘ₗ TensorProduct.mk ℂ D.V (V.V ⊗[ℂ] D.V) φ =
      (dualFunctional V φ).rTensor D.V := TensorProduct.ext' fun v ψ => rfl
  have h2 : (dualFunctional V φ).rTensor D.V ((η_ V D).1 (1 : ℂ)) = (1 : ℂ) ⊗ₜ ((1 : ℂ) • φ) :=
    (LinearMap.congr_fun h1 ((η_ V D).1 (1 : ℂ))).symm.trans h
  rw [hφ, LinearMap.rTensor_zero] at h2
  simpa using (congrArg (TensorProduct.lid ℂ D.V) h2).symm

section Coend

variable (F : Canon.CoendAlgebra (ClassicalRep G ℂ))

variable {F} in
/-- The representations span their coend. -/
theorem eq_top_of_ι_mem {S : Submodule ℂ F.pt.V}
    (h : ∀ (V : ClassicalRep G ℂ) [HasRightDual V] (t), (F.ι V).1 t ∈ S) : S = ⊤ := by
  let T : Submodule ℂ F.pt.V := Submodule.span ℂ
    {x | ∃ (V : ClassicalRep G ℂ) (_ : HasRightDual V) (t : _), (F.ι V).1 t = x}
  have hT (V : ClassicalRep G ℂ) [HasRightDual V] (t) : (F.ι V).1 t ∈ T :=
    Submodule.subset_span ⟨V, _, t, rfl⟩
  have hρ (a) : ∀ x ∈ T, F.pt.ρ a x ∈ T := Submodule.span_le (p := T.comap (F.pt.ρ a)) |>.2 <| by
    rintro _ ⟨V, _, t, rfl⟩
    exact (congrArg (· ∈ T) ((F.ι V).2.apply a t)).mp (hT V _)
  let d : Canon.CoendCowedge (ClassicalRep G ℂ) :=
    { pt := F.pt.restrict T hρ
      ι V _ := ⟨(F.ι V).1.codRestrict T (hT V), fun a => LinearMap.ext fun t =>
        Subtype.ext ((F.ι V).2.apply a t)⟩
      dinatural f := ClassicalRep.hom_ext (LinearMap.ext fun t =>
        Subtype.ext (LinearMap.congr_fun (congrArg Subtype.val (F.dinatural f)) t)) }
  obtain ⟨φ, hφ, -⟩ := F.isUniversal d
  have h1 : φ ≫ F.pt.restrictι T hρ = 𝟙 F.pt :=
    (F.isUniversal F.toCoendCowedge).unique
      (fun V _ => by rw [← Category.assoc, hφ]; rfl) fun V _ => Category.comp_id _
  refine eq_top_iff.2 fun x _ => ?_
  have hx : x ∈ T :=
    (congrArg (· ∈ T) (LinearMap.congr_fun (congrArg Subtype.val h1) x)).mp (φ.1 x).2
  refine Submodule.span_le.2 ?_ hx
  rintro _ ⟨V, _, t, rfl⟩
  exact h V t

variable {W : Submodule ℂ (ClassicalFunctions G)} (hW : ∀ a, ∀ f ∈ W, translate G a f ∈ W)
  [hfin : Module.Finite ℂ W]

/-- The vector of the coend that comes from a function in a finite-dimensional stable space. -/
def ofFunction : W →ₗ[ℂ] F.pt.V :=
  let X := (regularObject G).restrict W hW
  have : Module.Finite ℂ X.V := hfin
  letI := ClassicalRep.standardDual X
  (F.ι X).1 ∘ₗ TensorProduct.mk ℂ (Module.Dual ℂ W) W (evalAt G 1 ∘ₗ W.subtype)

variable {F}

/-- The vectors of the coend come from functions. -/
theorem ι_tmul_eq_ofFunction (V : ClassicalRep G ℂ) [HasRightDual V]
    (φ : (Vᘁ : ClassicalRep G ℂ).V) (h : ∀ v, dualEntries V (φ ⊗ₜ v) ∈ W) (v : V.V) :
    (F.ι V).1 (φ ⊗ₜ v) = ofFunction F hW ⟨_, h v⟩ := by
  let X := (regularObject G).restrict W hW
  have : Module.Finite ℂ X.V := hfin
  let _ := ClassicalRep.standardDual X
  let j : V ⟶ X :=
    ⟨(dualEntries V ∘ₗ TensorProduct.mk ℂ _ V.V φ).codRestrict W h, fun a => LinearMap.ext fun v =>
      Subtype.ext <| functional_injective G <| LinearMap.ext fun b =>
        (congrArg (dualFunctional V φ) (LinearMap.congr_fun (map_mul V.ρ b a) v)).symm.trans
          (functional_translate G a b (dualEntries V (φ ⊗ₜ v))).symm⟩
  let e : Module.Dual ℂ W := evalAt G 1 ∘ₗ W.subtype
  have h1 : (jᘁ).1 e = φ := dualFunctional_injective V <| LinearMap.ext fun u =>
    (LinearMap.congr_fun (congrArg Subtype.val (rightAdjointMate_comp_evaluation j))
      (e ⊗ₜ u)).trans (congrArg (dualFunctional V φ) (LinearMap.congr_fun (map_one V.ρ) u))
  exact (congrArg (fun ψ => (F.ι V).1 (ψ ⊗ₜ v)) h1).symm.trans
    (LinearMap.congr_fun (congrArg Subtype.val (F.dinatural j)) (e ⊗ₜ v)).symm

variable (F) in
/-- The function on `G` of a vector of the coend: that of `φ ⊗ v` is `φ (x v)`. -/
def coendFunction : F.pt.V →ₗ[ℂ] ClassicalFunctions G :=
  (framedLift fun _ => Points.of (AlgHom.id ℂ (ClassicalFunctions G))).toLinearMap ∘ₗ
    (pointDesc (isEquivariantPoint_universalPoint (g := 1) (.inl 0)) F).1

omit hfin in
/-- The function of a vector of a representation. -/
theorem coendFunction_ι (V : ClassicalRep G ℂ) [HasRightDual V] (t) :
    coendFunction F ((F.ι V).1 t) = dualEntries V t := by
  have h := LinearMap.congr_fun (congrArg Subtype.val
    (ι_pointDesc (isEquivariantPoint_universalPoint (g := 1) (.inl 0)) F V)) t
  refine (congrArg (framedLift fun _ => Points.of (AlgHom.id ℂ (ClassicalFunctions G))) h).trans ?_
  exact DFunLike.congr_fun (congrArg Points.hom (map_framedLift_universalPoint
    (fun _ : Loops 1 => Points.of (AlgHom.id ℂ (ClassicalFunctions G))) (.inl 0))) _

/-- The function of the vector of a function. -/
theorem coendFunction_ofFunction (f : W) : coendFunction F (ofFunction F hW f) = f := by
  let X := (regularObject G).restrict W hW
  have : Module.Finite ℂ X.V := hfin
  let _ := ClassicalRep.standardDual X
  refine (coendFunction_ι X _).trans (functional_injective G (LinearMap.ext fun a => ?_))
  refine (functional_translate G a 1 f.1).trans ?_
  rw [one_mul]

omit hfin in
/-- A vector of the coend comes from every large enough space of functions. -/
theorem exists_mem_range_ofFunction (x : F.pt.V) : ∃ S : Submodule ℂ (ClassicalFunctions G),
    S.FG ∧ ∀ (W : Submodule ℂ (ClassicalFunctions G)) (hW : ∀ a, ∀ f ∈ W, translate G a f ∈ W)
      [Module.Finite ℂ W], S ≤ W → x ∈ LinearMap.range (ofFunction F hW) := by
  let P : Submodule ℂ F.pt.V :=
    { carrier := {x | ∃ S : Submodule ℂ (ClassicalFunctions G), S.FG ∧
        ∀ (W : Submodule ℂ (ClassicalFunctions G)) (hW : ∀ a, ∀ f ∈ W, translate G a f ∈ W)
          [Module.Finite ℂ W], S ≤ W → x ∈ LinearMap.range (ofFunction F hW)}
      zero_mem' := ⟨⊥, Submodule.fg_bot, fun W hW _ _ => zero_mem _⟩
      add_mem' := fun ⟨S, hS, h⟩ ⟨T, hT, h'⟩ => ⟨S ⊔ T, hS.sup hT, fun W hW _ hST =>
        add_mem (h W hW (le_sup_left.trans hST)) (h' W hW (le_sup_right.trans hST))⟩
      smul_mem' := fun c x ⟨S, hS, h⟩ => ⟨S, hS, fun W hW _ hSW =>
        Submodule.smul_mem _ c (h W hW hSW)⟩ }
  suffices P = ⊤ from this.ge (Submodule.mem_top (x := x))
  refine eq_top_of_ι_mem fun V _ t => ?_
  have := ClassicalRep.finite_of_hasRightDual V
  refine (TensorProduct.span_tmul_eq_top ℂ _ V.V).ge.trans
    (Submodule.span_le (p := P.comap (F.ι V).1) |>.2 ?_) (Submodule.mem_top (x := t))
  rintro _ ⟨φ, v, rfl⟩
  exact ⟨LinearMap.range (dualEntries V ∘ₗ TensorProduct.mk ℂ _ V.V φ),
    Module.Finite.iff_fg.1 (Module.Finite.range _), fun W hW _ h =>
      ⟨_, (ι_tmul_eq_ofFunction hW V φ (fun u => h ⟨u, rfl⟩) v).symm⟩⟩

variable (F)

omit hfin in
/-- **The coend of `Rep(G)` is the space of functions on `G`.** -/
theorem bijective_coendFunction : Function.Bijective (coendFunction F) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun f => ?_⟩
  · obtain ⟨S, hS, h⟩ := exists_mem_range_ofFunction x
    obtain ⟨(W : Submodule ℂ (ClassicalFunctions G)), hSW, (hW : Module.Finite ℂ W), hWρ⟩ :=
      (regularObject G).exists_finite_subobject_of_fg S hS
    obtain ⟨f, rfl⟩ := h W hWρ hSW
    have hf : f = 0 := Subtype.ext ((coendFunction_ofFunction hWρ f).symm.trans hx)
    rw [hf, map_zero]
  · obtain ⟨(W : Submodule ℂ (ClassicalFunctions G)), hf, (hW : Module.Finite ℂ W), hWρ⟩ :=
      (regularObject G).locallyFinite f
    exact ⟨_, coendFunction_ofFunction hWρ ⟨f, hf⟩⟩

omit hfin in
/-- The map of an equivariant point evaluates the functions at it. -/
theorem pointDesc_apply {g : ℕ}
    {P : Points ℂ (ClassicalFunctions G) (FramedRing (ClassicalFunctions G) g)}
    (hP : IsEquivariantPoint G g P) (x : F.pt.V) :
    (pointDesc hP F).1 x = P.hom (coendFunction F x) := by
  suffices LinearMap.eqLocus (pointDesc hP F).1 (P.hom.toLinearMap ∘ₗ coendFunction F) = ⊤ from
    this.ge (Submodule.mem_top (x := x))
  refine eq_top_of_ι_mem fun V _ t => ?_
  exact (LinearMap.congr_fun (congrArg Subtype.val (ι_pointDesc hP F V)) t).trans
    (congrArg P.hom (coendFunction_ι V t)).symm

end Coend

end FurtherNotions.ClassicalPattern

end
