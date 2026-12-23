import Canon.AlgebraicTopology.FactorizationHomology.ConicalTensor
import Canon.FactorizationHomology.SurfaceHomology
import Canon.Lemmas.InfinityCat.CoherentFullCoCartesian
import Canon.Lemmas.InfinityCat.LeftKanExtensionNerve
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.NerveGroupoid
import Canon.Lemmas.InfinityCat.OverSliceCone
import Canon.Lemmas.Topology.Conical.Examples
import Canon.Lemmas.Topology.Conical.FamilyVertices

/-!
# The empty disk over a manifold

When all basics are allowed, every disk over a manifold receives a map from the empty disk, so
the disks over a manifold are connected.

## Main results

* `FurtherTheory.BManifold.exists_emptyDisk`: the maps from the empty disk.
* `FurtherTheory.BManifold.isLeftKanExtendedAt_of_isIso`: a functor to an ordinary category that
  inverts every embedding is a left Kan extension of its restriction to disks.
-/

noncomputable section

open CategoryTheory Opposite Simplicial SSet InfinityCat Topology Topology.ConicalLevel
  Topology.SnglrFam

namespace FurtherTheory.BManifold

open _root_.BManifold

/-- The empty manifold. -/
def empty : SnglrInfty :=
  Conical.finiteSet PEmpty

instance : IsEmpty empty.space.carrier :=
  inferInstanceAs (IsEmpty PEmpty)

instance : SecondCountableTopology empty.space.carrier :=
  inferInstanceAs (SecondCountableTopology PEmpty)

/-- The empty manifold embeds in every singular manifold. -/
def fromEmpty (X : SnglrInfty) : empty ⟶ X :=
  ⟨fun z => isEmptyElim (α := empty.space.carrier) z.2, Supplements.isOpenEmbeddingFamily_iff.2
    ⟨.of_continuous_injective_isOpenMap continuous_of_discreteTopology
        (fun a => isEmptyElim (α := empty.space.carrier) a.2)
        (fun s _ => Set.image_eq_empty.2 (Set.eq_empty_of_isEmpty s) ▸ isOpen_empty),
      fun z => isEmptyElim (α := empty.space.carrier) z.2,
      fun φ _ _ _ _ _ => isEmptyElim (α := empty.space.carrier) (φ.map (0, OpenCone.apex)),
      fun _ _ _ _ ψ _ => isEmptyElim (α := empty.space.carrier) (ψ.map (0, OpenCone.apex))⟩⟩

/-- A morphism out of a family of empty manifolds is its map of index sets. -/
theorem hom_ext_of_isEmpty {X Y : SnglrFam} (h : ∀ i, IsEmpty (X.mem i).space.carrier)
    {f g : X ⟶ Y} (hi : f.index = g.index) : f = g :=
  HomSimplex.ext' hi fun i _ _ _ => Subtype.ext (funext fun z => (h i).elim z.2)

/-- A family with one member. -/
abbrev one (X : SnglrInfty) : SnglrFam :=
  ⟨1, fun _ => X⟩

/-- An edge over the pointed set with one element is an embedding of manifolds. -/
theorem exists_eq_edge {e : snglrTensorNerve _⦋1⦌}
    (he : e ∈ (fibre snglrTensorNerve.proj (NFin.pt.{1} 1)).obj (op ⦋1⦌)) :
    ∃ (X Y : _) (f : one X ⟶ one Y), f.index = some ∧
      e = (CoherentNerve.ofNerve SnglrFam).app (op ⦋1⦌) (ComposableArrows.mk₁ f) := by
  obtain ⟨X, Y, f, rfl⟩ : ∃ (X Y : SnglrFam) (f : X ⟶ Y),
      e = (CoherentNerve.ofNerve SnglrFam).app (op ⦋1⦌) (ComposableArrows.mk₁ f) :=
    ⟨_, _, _, CoherentNerve.eq_ofOrderFunctor_mk₁ e⟩
  obtain ⟨φ, hφ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 he
  replace hφ := hφ.trans (CoherentNerve.toNerveApp_ofNerve_mk₁ isConstantOnEdges_indexFunctor f)
  have hiso : IsIso (indexFunctor.map f) := by
    have : ∀ A : ComposableArrows FinPtd.{1} 1, NFin.{1}.map φ.op (NFin.pt 1) = A →
        IsIso (A.map' 0 1) := by
      rintro _ rfl
      exact inferInstanceAs (IsIso (𝟙 _))
    exact this _ hφ
  obtain ⟨m, X⟩ := X
  obtain ⟨n, Y⟩ := Y
  obtain rfl : 1 = m := congrArg (fun S : ComposableArrows FinPtd.{1} 1 => (S.obj 0).card) hφ
  obtain rfl : 1 = n := congrArg (fun S : ComposableArrows FinPtd.{1} 1 => (S.obj 1).card) hφ
  obtain ⟨X, rfl⟩ : ∃ X₀, X = fun _ => X₀ :=
    ⟨X 0, funext fun i => congrArg X (Subsingleton.elim i 0)⟩
  obtain ⟨Y, rfl⟩ : ∃ Y₀, Y = fun _ => Y₀ :=
    ⟨Y 0, funext fun i => congrArg Y (Subsingleton.elim i 0)⟩
  refine ⟨X, Y, f, funext fun i => ?_, rfl⟩
  have h : (f.index i).bind (inv (indexFunctor.map f)) = some i :=
    congrFun (IsIso.hom_inv_id (indexFunctor.map f)) i
  cases hi : f.index i with
  | none => exact (Option.some_ne_none i (hi ▸ h).symm).elim
  | some j => exact congrArg some (Subsingleton.elim (α := Fin 1) j i)

/-- An embedding of manifolds lies over the pointed set with one element. -/
theorem ofNerve_mk₁_mem {X Y : _} (f : one X ⟶ one Y) (hf : f.index = some) :
    (CoherentNerve.ofNerve SnglrFam).app (op ⦋1⦌) (ComposableArrows.mk₁ f) ∈
      (fibre snglrTensorNerve.proj (NFin.pt.{1} 1)).obj (op ⦋1⦌) := by
  refine (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.const _ _ 0, Eq.trans ?_
    (CoherentNerve.toNerveApp_ofNerve_mk₁ isConstantOnEdges_indexFunctor f).symm⟩
  exact ComposableArrows.ext₁ rfl rfl
    (hf.symm.trans ((Category.id_comp _).trans (Category.comp_id (indexFunctor.map f))).symm)

/-- Two embeddings of manifolds lie over the pointed set with one element. -/
theorem ofNerve_mk₂_mem {X Y Z : _} (f : one X ⟶ one Y) (g : one Y ⟶ one Z)
    (hf : f.index = some) (hg : g.index = some) :
    (CoherentNerve.ofNerve SnglrFam).app (op ⦋2⦌) (ComposableArrows.mk₂ f g) ∈
      (fibre snglrTensorNerve.proj (NFin.pt.{1} 1)).obj (op ⦋2⦌) := by
  refine (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.const _ _ 0, Eq.trans ?_
    (CoherentNerve.toNerveApp_ofOrderFunctor isConstantOnEdges_indexFunctor 2 _).symm⟩
  exact ComposableArrows.ext₂ rfl rfl rfl
    (hf.symm.trans ((Category.id_comp _).trans (Category.comp_id (indexFunctor.map f))).symm)
    (hg.symm.trans ((Category.id_comp _).trans (Category.comp_id (indexFunctor.map g))).symm)

variable {B : CategoryOfBasics} (hB : ∀ n, Function.Bijective
  ((alongMembers.toBase snglrMarkedNerve.forget snglrMarkedNerve.member (forgetOn B ⊤)).app n))

include hB

/-- With all basics allowed, every disk over a manifold receives a map from the empty disk. -/
theorem exists_emptyDisk (M : (underlying (mfldTensor.proj B ⊤) : SSet.{1}) _⦋0⦌) :
    ∃ k₀ : (subcomplexOver (mfldTensor.proj B ⊤) (Disk B ⊤) M : SSet.{1}) _⦋0⦌,
      ∀ k, Nonempty (Edge k₀ k) := by
  let U : SSet.{1} := underlying (mfldTensor.proj B ⊤)
  let β : U ⟶ snglrTensorNerve := (underlying (mfldTensor.proj B ⊤)).ι ≫ alongMembers.toBase _ _ _
  let N : nerve SnglrFam ⟶ snglrTensorNerve := CoherentNerve.ofNerve SnglrFam
  have hlift : ∀ {n} (s : snglrTensorNerve.obj n),
      s ∈ (fibre snglrTensorNerve.proj (NFin.pt.{1} 1)).obj n → ∃ x : U.obj n, β.app n x = s :=
    fun s hs => by
      obtain ⟨x, rfl⟩ := (hB _).2 s
      exact ⟨⟨x, hs⟩, rfl⟩
  have hinj : ∀ {n} (x y : U.obj n), β.app n x = β.app n y → x = y := fun x y h =>
    Subtype.ext ((hB _).1 h)
  have hδ : ∀ {n} (i : Fin (n + 2)) (x : U _⦋n + 1⦌) s, β.app _ x = N.app (op ⦋n + 1⦌) s →
      β.app _ (U.δ i x) = N.app (op ⦋n⦌) ((nerve SnglrFam).δ i s) := fun i x s h =>
    (SSet.δ_naturality_apply β i x).trans ((congrArg _ h).trans
      (SSet.δ_naturality_apply N i s).symm)
  let v (X) : one empty ⟶ one X := ⟨⟨some, fun _ _ _ => fromEmpty _⟩,
    fun i i' _ _ _ hne _ => absurd (Subsingleton.elim (α := Fin 1) i i') hne⟩
  have hd₀ : ∀ {X Y : SnglrFam} (f : X ⟶ Y), (nerve SnglrFam).δ 0 (ComposableArrows.mk₁ f) =
    ComposableArrows.mk₀ Y := fun _ => ComposableArrows.ext₀ rfl
  have hd₁ : ∀ {X Y : SnglrFam} (f : X ⟶ Y), (nerve SnglrFam).δ 1 (ComposableArrows.mk₁ f) =
    ComposableArrows.mk₀ X := fun _ => ComposableArrows.ext₀ rfl
  -- the manifold
  obtain ⟨X, hX⟩ : ∃ X, β.app _ M = famVertex (one X) := by
    obtain ⟨X, Y, f, -, hf⟩ := exists_eq_edge (U.σ 0 M).2
    exact ⟨X, (congrArg (β.app _)
      (SSet.δ_comp_σ_succ_apply (S := U) (i := (0 : Fin 1)) M)).symm.trans
        ((hδ 1 (U.σ 0 M) _ hf).trans (congrArg _ (hd₁ f)))⟩
  obtain ⟨ε₀, hε₀⟩ := hlift _ (ofNerve_mk₁_mem (v X) rfl)
  have h₀ : U.δ 0 ε₀ = M := hinj _ _ ((hδ 0 ε₀ _ hε₀).trans ((congrArg _ (hd₀ _)).trans hX.symm))
  have hD : (U.δ 1 ε₀).1 ∈ diskFamilies B ⊤ := by
    intro m hm
    have hb : (U.δ 1 ε₀).1.base = famVertex (one empty) :=
      (hδ 1 ε₀ _ hε₀).trans (congrArg _ (hd₁ _))
    obtain ⟨i, rfl⟩ := exists_ptVertex (one empty) m
      (hm.trans ((snglrTensorNerve.map_id_apply _ _).trans hb))
    have hs : BManifold.space (B := B) ((U.δ 1 ε₀).1.lift (𝟙 _) _ hm).1 = empty.space :=
      (congrArg snglrNerve.space (((U.δ 1 ε₀).1.over (𝟙 _) _ hm).trans
        (member_ptVertex _ i))).trans (snglrNerve.space_vertex _)
    have hE : IsEmpty (BManifold.space (B := B) ((U.δ 1 ε₀).1.lift (𝟙 _) _ hm).1).carrier := by
      rw [hs]
      infer_instance
    exact ⟨Empty, inferInstance, fun i => i.elim, fun i => i.elim, fun i => i.elim,
      fun i => i.elim, (Set.iUnion_of_empty _).trans (Set.eq_univ_of_forall fun a => hE.elim a)⟩
  refine ⟨⟨altSliceOver.coneVertex M ε₀ h₀, ?_⟩, fun k => ?_⟩
  · change ((altSliceOver.forget _).app _ (altSliceOver.coneVertex M ε₀ h₀)).1 ∈
      (Disk B ⊤).obj (op ⦋0⦌)
    rw [altSliceOver.forget_app_coneVertex]
    exact (vertex_mem_fullSubcomplex_iff _).2 hD
  obtain ⟨ε, hε, hk⟩ : ∃ (ε : U _⦋1⦌) (hε : U.δ 0 ε = M),
    k.1 = altSliceOver.coneVertex M ε hε := ⟨_, altSliceOver.exists_eq_coneVertex M k.1⟩
  have hεD : (U.δ 1 ε).1 ∈ diskFamilies B ⊤ := by
    have h : ((altSliceOver.forget _).app _ k.1).1 ∈ (Disk B ⊤).obj (op ⦋0⦌) := k.2
    rw [hk, altSliceOver.forget_app_coneVertex] at h
    exact (vertex_mem_fullSubcomplex_iff _).1 h
  obtain ⟨D, Y, f, hf, hfε⟩ := exists_eq_edge ε.2
  obtain rfl : Y = X := by
    have h := famVertex_injective ((congrArg _ (hd₀ f)).symm.trans ((hδ 0 ε _ hfε).symm.trans
      ((congrArg _ hε).trans hX)))
    exact congrFun (eq_of_heq (Sigma.mk.inj_iff.1 h).2) 0
  obtain ⟨θ, hθ⟩ := hlift _ (ofNerve_mk₂_mem (v D) f rfl hf)
  have hθ₀ : U.δ 0 θ = ε := hinj _ _ ((hδ 0 θ _ hθ).trans
    ((congrArg _ (nerve.δ₀_mk₂_eq _ _)).trans hfε.symm))
  have hv : v D ≫ f = v Y := hom_ext_of_isEmpty
    (fun _ => inferInstanceAs (IsEmpty empty.space.carrier)) (funext fun i => congrFun hf i)
  have hθ₁ : U.δ 1 θ = ε₀ := hinj _ _ ((hδ 1 θ _ hθ).trans ((congrArg _
    ((nerve.δ₁_mk₂_eq _ _).trans (congrArg ComposableArrows.mk₁ hv))).trans hε₀.symm))
  have hθM : U.δ 0 (U.δ 0 θ) = M := by rw [hθ₀, hε]
  have hθM' : U.δ 0 (U.δ 1 θ) = M := by rw [hθ₁, h₀]
  refine ⟨Edge.mk ⟨altSliceOver.coneEdge M θ hθM, ?_⟩ (Subtype.ext ?_) (Subtype.ext ?_)⟩
  · change ((altSliceOver.forget _).app _ (altSliceOver.coneEdge M θ hθM)).1 ∈
      (Disk B ⊤).obj (op ⦋1⦌)
    rw [altSliceOver.forget_app_coneEdge]
    refine mem_fullSubcomplex_of_edge (Edge.mk (U.δ 2 θ).1 rfl rfl) ?_ ?_
    · have h : U.δ 1 (U.δ 2 θ) = U.δ 1 (U.δ 1 θ) :=
        (SSet.δ_comp_δ_self_apply (S := U) (i := (1 : Fin 2)) θ).symm
      exact (congrArg (fun x : U _⦋0⦌ => x.1 ∈ diskFamilies B ⊤) (hθ₁ ▸ h)).mpr hD
    · have h : U.δ 0 (U.δ 2 θ) = U.δ 1 (U.δ 0 θ) :=
        SSet.δ_comp_δ_apply (S := U) (i := (0 : Fin 2)) (j := 1) (by decide) θ
      exact (congrArg (fun x : U _⦋0⦌ => x.1 ∈ diskFamilies B ⊤) (hθ₀ ▸ h)).mpr hεD
  · exact (altSliceOver.δ_one_coneEdge M θ hθM hθM').trans
      (altSliceOver.coneVertex_congr hθ₁ hθM' h₀)
  · exact (altSliceOver.δ_zero_coneEdge M θ hθM).trans
      ((altSliceOver.coneVertex_congr hθ₀ hθM hε).trans hk.symm)

/-- With all basics allowed, a functor to an ordinary category that inverts every embedding is a
left Kan extension of its restriction to disks. -/
theorem isLeftKanExtendedAt_of_isIso {V : SSet.{1}} {q : V ⟶ NFin.{1}} {C : Type 1}
    [Category.{0} C] (e : nerve C ≅ (underlying q : SSet.{1})) {F : mfldTensor B ⊤ ⟶ V}
    (hF : F ≫ q = mfldTensor.proj B ⊤)
    (hiso : ∀ ε : (underlying (mfldTensor.proj B ⊤) : SSet.{1}) _⦋1⦌,
      IsIso (ComposableArrows.hom (e.inv.app _ ((underlyingMap F hF).app _ ε))))
    (M : (underlying (mfldTensor.proj B ⊤) : SSet.{1}) _⦋0⦌) :
    IsLeftKanExtendedAt q (mfldTensor.proj B ⊤) (Disk B ⊤) F M := by
  obtain ⟨k₀, hk⟩ := exists_emptyDisk hB M
  refine (isColimitCocone_subcomplexOverCocone_underlyingMap_iff M F hF).1
    ((isColimitCocone_comp_iso_iff e.inv _ _).1 ?_)
  have hx : ι₁ ≫ subcomplexOverCocone (mfldTensor.proj B ⊤) (Disk B ⊤) M ≫ underlyingMap F hF =
      const ((underlyingMap F hF).app _ M) := by
    rw [← Category.assoc, ι₁_subcomplexOverCocone, const_comp]
  obtain ⟨a, α, ha, hα, -⟩ := exists_legs_of_cocone.{0, 1}
    ((subcomplexOverCocone (mfldTensor.proj B ⊤) (Disk B ⊤) M ≫ underlyingMap F hF) ≫ e.inv) rfl
    (e.inv.app _ ((underlyingMap F hF).app _ M)) (ι₁_comp_comp_eq_const e.inv hx)
  rw [ha]
  refine isColimitCocone_nerve_of_isIso_legs.{0, 1} _ rfl
    (ha ▸ ι₁_comp_comp_eq_const e.inv hx) hα (fun k => ?_) k₀ hk
  have h := hiso ((subcomplexOverCocone (mfldTensor.proj B ⊤) (Disk B ⊤) M).app _
    ((subcomplexOver (mfldTensor.proj B ⊤) (Disk B ⊤) M : SSet.{1}).σ 0 k,
      SSet.yonedaEquiv (𝟙 Δ[1])))
  exact (congrArg (fun A : ComposableArrows C 1 => IsIso A.hom) (hα k)).mp h

end FurtherTheory.BManifold
