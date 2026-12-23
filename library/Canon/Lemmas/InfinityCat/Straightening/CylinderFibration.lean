import Canon.Lemmas.InfinityCat.LeftStraighten.Cylinder
import Canon.Lemmas.InfinityCat.Straightening.Basic

/-!
# Cylinders of maps of coCartesian families

Let `T` be a simplicial set over `Δ[1]` with part `T₀` over `0`, let `F` be a coCartesian family
over `T₀`, `G` one over `T` and `f` a map from `F` to the restriction of `G` that preserves
coCartesian edges.  The cylinder of `f` is a coCartesian family: an edge over `T₀` is coCartesian
exactly when it is one of `F`, and any other edge exactly when its component in `G` is.

## Main results

* `InfinityCat.Straightening.isCoCartesianFamily_cylinder`
* `InfinityCat.Straightening.isCoCartesianEdge_cylinder_zero_iff`,
  `InfinityCat.Straightening.isCoCartesianEdge_cylinder_iff_of_notMem`: its coCartesian edges.
* `InfinityCat.Straightening.isCoCartesianEdge_cylinderToTarget`: the map to the target
  preserves coCartesian edges.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite Limits

namespace InfinityCat.Straightening

open LeftStraighten Family

/-- A map over the base between coCartesian fibrations sends a coCartesian edge to a coCartesian
edge as soon as it does so for one coCartesian edge with the same source and the same image. -/
theorem isCoCartesianEdge_app_of_same_source {X Y S : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S}
    (hp : IsCoCartesianFibration p) (hq : IsCoCartesianFibration q) (φ : X ⟶ Y) (hφ : φ ≫ q = p)
    {e t : X _⦋1⦌} (he : IsCoCartesianEdge p e) (ht : IsCoCartesianEdge p t)
    (hsrc : X.δ 1 e = X.δ 1 t) (himg : p.app _ e = p.app _ t)
    (hφe : IsCoCartesianEdge q (φ.app _ e)) : IsCoCartesianEdge q (φ.app _ t) := by
  obtain ⟨σ, hσ₂, hσ₁, hσp⟩ := he.exists_two_simplex t hsrc.symm (S.σ 1 (p.app _ t))
    ((δ_comp_σ_succ_apply (n := 1) 1 _).trans himg.symm) (δ_comp_σ_self_apply (n := 1) 1 _)
  have hd : IsCoCartesianEdge p (X.δ 0 σ) :=
    isCoCartesianEdge_second hp σ (hσ₂ ▸ he) (hσ₁ ▸ ht)
  have := hp.1
  have hs : p.app _ (X.δ 0 σ) = S.σ 0 (S.δ 0 (p.app _ t)) := by
    rw [δ_naturality_apply, hσp]
    exact δ_comp_σ_of_le_apply (n := 0) (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl _
  obtain ⟨I⟩ := hd.invStruct_of_degenerate hs
  have hid : IsCoCartesianEdge q (φ.app _ (X.δ 0 σ)) :=
    isCoCartesianEdge_of_vertical_invertible hq ((Edge.mk' (X.δ 0 σ)).map φ)
      ⟨(I.map φ).inv, (I.map φ).inv, ⟨(I.map φ).homInvId⟩, ⟨(I.map φ).invHomId⟩⟩
      ((ConcreteCategory.congr_hom (NatTrans.congr_app hφ _) (X.δ 0 σ)).trans hs)
  have := isCoCartesianEdge_long hq (φ.app _ σ)
    (by rw [← δ_naturality_apply, hσ₂]; exact hφe) (by rw [← δ_naturality_apply]; exact hid)
  rwa [← δ_naturality_apply, hσ₁] at this

variable {T : SSet.{u}} {τ : T ⟶ Δ[1]} {F : Family (zeroPart τ : SSet.{u})} {G : Family T}
  (f : Family.Hom F (G.pull (zeroPart τ).ι))

/-- The part of the cylinder over `0` is the source, as a base change. -/
theorem isPullback_cylinderZeroIso :
    IsPullback (cylinderZeroIso f).totalMap ((cylinder f).pull (zeroPart τ).ι).proj F.proj
      (𝟙 (zeroPart τ : SSet.{u})) :=
  have : IsIso (cylinderZeroIso f).totalMap :=
    inferInstanceAs (IsIso (cylinderZeroIso f).totalIso.hom)
  IsPullback.of_horiz_isIso (⟨(cylinderZeroIso f).totalIso_hom_proj.trans
      (Category.comp_id _).symm⟩ : CommSq (cylinderZeroIso f).totalMap
        ((cylinder f).pull (zeroPart τ).ι).proj F.proj (𝟙 _))

/-- Over `0` the map to the target is the given map. -/
theorem pullMap_cylinderToTarget :
    (cylinder f).pullMap (zeroPart τ).ι ≫ (cylinderToTarget f).totalMap =
      (cylinderZeroIso f).totalMap ≫ f.totalMap ≫ G.pullMap (zeroPart τ).ι := by
  ext d t
  refine congrArg (Sigma.mk t.1.1) ?_
  exact ((t.2.app_base (𝟙 d) t.1 _).trans (G.act_id _ _)).symm

variable {f}

/-- An edge of the cylinder is coCartesian when its component in the target is and, if it lies
over `0`, the corresponding edge of the source is. -/
theorem isCoCartesianEdge_cylinder_of {t : (cylinder f).total _⦋1⦌}
    (htop : IsCoCartesianEdge G.proj ((cylinderToTarget f).totalMap.app _ t))
    (hzero : ∀ a : ((cylinder f).pull (zeroPart τ).ι).total _⦋1⦌,
      ((cylinder f).pullMap (zeroPart τ).ι).app _ a = t →
        IsCoCartesianEdge F.proj ((cylinderZeroIso f).totalMap.app _ a)) :
    IsCoCartesianEdge (cylinder f).proj t := by
  intro n σ₀ a w hd
  by_cases h0 : SSet.yonedaEquiv a ∈ (zeroPart τ).obj (op ⦋n + 2⦌)
  · obtain ⟨c, hc⟩ := exists_zeroPart_factor a h0
    let σ₀' := (cylinder f).pullLift (zeroPart τ).ι (Λ[n + 2, 0].ι ≫ c) σ₀
      (by rw [Category.assoc, hc, w])
    have h := hzero (σ₀'.app _ (hornInitialEdge n))
      ((ConcreteCategory.congr_hom (NatTrans.congr_app
        (pullLift_pullMap _ _ _ _ _ : σ₀' ≫ _ = σ₀) _) _).trans hd)
    obtain ⟨σ, hσ, hσp⟩ := (IsCoCartesianEdge.of_isPullback (isPullback_cylinderZeroIso f) h) n σ₀' c
      (pullLift_proj _ _ _ _ _) rfl
    refine ⟨σ ≫ (cylinder f).pullMap (zeroPart τ).ι, ?_, ?_⟩
    · rw [reassoc_of% hσ, pullLift_pullMap]
    · rw [Category.assoc, pullMap_proj, reassoc_of% hσp, hc]
  · obtain ⟨l, hl, hlp⟩ := htop n (σ₀ ≫ (cylinderToTarget f).totalMap) a
      (by rw [Category.assoc, Family.Hom.totalMap_proj, w]) (congrArg (fun e => (cylinderToTarget f).totalMap.app _ e) hd)
    obtain ⟨g, hg₁, hg₂, -⟩ := exists_cylinder_lift Λ[n + 2, 0].ι
      (exists_horn_of_ne_last (Fin.last_pos.ne)) σ₀ l a h0 w hlp hl.symm
    exact ⟨g, hg₁, hg₂⟩

/-- The cylinder of a map of coCartesian families is an inner fibration. -/
theorem innerFibration_cylinder (hF : IsCoCartesianFamily F) (hG : IsCoCartesianFamily G)
    (f : Family.Hom F (G.pull (zeroPart τ).ι)) : InnerFibration (cylinder f).proj := by
  refine ⟨fun _ _ _ hi => ?_⟩
  induction hi with | @intro n k h₀ hk => ?_
  refine ⟨fun {σ₀ a} sq => ?_⟩
  have hmem := innerHornInclusions.intro.{u} k h₀ hk
  by_cases h0 : SSet.yonedaEquiv a ∈ (zeroPart τ).obj (op ⦋n + 2⦌)
  · obtain ⟨c, hc⟩ := exists_zeroPart_factor a h0
    have := (innerFibration_of_isPullback (isPullback_cylinderZeroIso f) hF.1).mem _ hmem
    have sq' : CommSq ((cylinder f).pullLift (zeroPart τ).ι (Λ[n + 2, k].ι ≫ c) σ₀ (by
        rw [Category.assoc, hc, sq.w])) Λ[n + 2, k].ι
        ((cylinder f).pull (zeroPart τ).ι).proj c :=
      ⟨pullLift_proj _ _ _ _ _⟩
    exact ⟨⟨⟨sq'.lift ≫ (cylinder f).pullMap (zeroPart τ).ι,
      by rw [sq'.fac_left_assoc, pullLift_pullMap],
      by rw [Category.assoc, pullMap_proj, sq'.fac_right_assoc, hc]⟩⟩⟩
  · have := hG.1.mem _ hmem
    have sq' : CommSq (σ₀ ≫ (cylinderToTarget f).totalMap) Λ[n + 2, k].ι G.proj a :=
      ⟨by rw [Category.assoc, Family.Hom.totalMap_proj, sq.w]⟩
    obtain ⟨g, hg₁, hg₂, -⟩ := exists_cylinder_lift Λ[n + 2, k].ι
      (exists_horn_of_ne_last (Fin.ne_of_lt hk)) σ₀ sq'.lift a h0 sq.w sq'.fac_right
      sq'.fac_left.symm
    exact ⟨⟨⟨g, hg₁, hg₂⟩⟩⟩

/-- An edge over `0` has a unique preimage in the part of the cylinder over `0`. -/
theorem pullMap_cylinder_injective {d : SimplexCategoryᵒᵖ} :
    Function.Injective (((cylinder f).pullMap (zeroPart τ).ι).app d) := fun _ _ h =>
  app_ext_of_isPullback (isPullback_pullMap (cylinder f) (zeroPart τ).ι) h
    (Subtype.ext (congrArg (fun t : (cylinder f).total.obj d => t.1) h))

variable (hF : IsCoCartesianFamily F) (hG : IsCoCartesianFamily G)
  (hf : ∀ a, IsCoCartesianEdge F.proj a →
    IsCoCartesianEdge (G.pull (zeroPart τ).ι).proj (f.totalMap.app _ a))
include hF hG hf

/-- Edges of the base lift to edges of the cylinder that are coCartesian there and in the
target. -/
theorem exists_isCoCartesianEdge_cylinder (x : (cylinder f).total _⦋0⦌) (b : T _⦋1⦌)
    (hx : T.δ 1 b = (cylinder f).proj.app _ x) :
    ∃ e, (cylinder f).total.δ 1 e = x ∧ (cylinder f).proj.app _ e = b ∧
      IsCoCartesianEdge (cylinder f).proj e ∧
        IsCoCartesianEdge G.proj ((cylinderToTarget f).totalMap.app _ e) := by
  by_cases h0 : b ∈ (zeroPart τ).obj (op ⦋1⦌)
  · let b₀ : (zeroPart τ : SSet.{u}) _⦋1⦌ := ⟨b, h0⟩
    obtain ⟨x₀, hx₀, hx₀p⟩ := exists_app_of_isPullback
      (isPullback_pullMap (cylinder f) (zeroPart τ).ι) x ((zeroPart τ : SSet.{u}).δ 1 b₀) hx.symm
    obtain ⟨a, ha₁, hap, ha⟩ :=
      (IsCoCartesianFamily.of_iso hF (cylinderZeroIso f)).2 x₀ b₀ hx₀p.symm
    have haF : IsCoCartesianEdge F.proj ((cylinderZeroIso f).totalMap.app _ a) :=
      (isCoCartesianEdge_app_iff_of_isPullback hF (isPullback_cylinderZeroIso f) a).2 ha
    have htop : IsCoCartesianEdge G.proj ((cylinderToTarget f).totalMap.app _
        (((cylinder f).pullMap (zeroPart τ).ι).app _ a)) := by
      rw [show (cylinderToTarget f).totalMap.app _ (((cylinder f).pullMap (zeroPart τ).ι).app _ a) =
        (G.pullMap (zeroPart τ).ι).app _ (f.totalMap.app _ ((cylinderZeroIso f).totalMap.app _ a))
        from ConcreteCategory.congr_hom (NatTrans.congr_app (pullMap_cylinderToTarget f) _) a]
      exact (isCoCartesianEdge_app_iff_of_isPullback hG (isPullback_pullMap _ _) _).2 (hf _ haF)
    refine ⟨((cylinder f).pullMap (zeroPart τ).ι).app _ a,
      by rw [← δ_naturality_apply, ha₁, hx₀], congrArg Subtype.val hap,
      isCoCartesianEdge_cylinder_of htop fun a' ha' => ?_, htop⟩
    rwa [pullMap_cylinder_injective ha']
  · obtain ⟨e, he₁, hep, he⟩ := hG.2 ((cylinderToTarget f).totalMap.app _ x) b hx
    have : Mono (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) :=
      mono_of_mono_fac (stdSimplex.δ_comp_σ_succ.{u} (i := (0 : Fin 1)))
    obtain ⟨g, hg₁, hg₂, hg₃⟩ := exists_cylinder_lift
      (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1])
      (fun {d} s hs => ⟨stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0), by
        refine stdSimplex.ext _ _ fun j => ?_
        exact ((Fin.exists_fin_two.1 ⟨_, rfl⟩).resolve_right (hs j)).symm⟩)
      (SSet.yonedaEquiv.symm x) (SSet.yonedaEquiv.symm e) (SSet.yonedaEquiv.symm b)
      (by rwa [Equiv.apply_symm_apply])
      (by rw [SSet.yonedaEquiv_symm_comp, stdSimplex.δ_comp_yonedaEquiv_symm, hx])
      (by rw [SSet.yonedaEquiv_symm_comp, hep])
      (by rw [SSet.yonedaEquiv_symm_comp, stdSimplex.δ_comp_yonedaEquiv_symm, he₁])
    have hgb : (cylinder f).proj.app _ (SSet.yonedaEquiv g) = b := by
      rw [← SSet.yonedaEquiv_comp, hg₂, Equiv.apply_symm_apply]
    have htop : IsCoCartesianEdge G.proj
        ((cylinderToTarget f).totalMap.app _ (SSet.yonedaEquiv g)) := by
      rw [← SSet.yonedaEquiv_comp, hg₃, Equiv.apply_symm_apply]
      exact he
    refine ⟨SSet.yonedaEquiv g, SSet.yonedaEquiv.symm.injective ?_, hgb,
      isCoCartesianEdge_cylinder_of htop fun a ha => absurd ?_ h0, htop⟩
    · rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, hg₁]
    · rw [← hgb, ← ha]
      exact a.1.2

/-- **The cylinder of a map of coCartesian families is coCartesian.** -/
theorem isCoCartesianFamily_cylinder : IsCoCartesianFamily (cylinder f) :=
  ⟨innerFibration_cylinder hF hG f, fun x b hx =>
    let ⟨e, he₁, hep, he, _⟩ := exists_isCoCartesianEdge_cylinder hF hG hf x b hx
    ⟨e, he₁, hep, he⟩⟩

/-- An edge over `0` is coCartesian in the cylinder exactly when it is one of the source. -/
theorem isCoCartesianEdge_cylinder_zero_iff
    (a : ((cylinder f).pull (zeroPart τ).ι).total _⦋1⦌) :
    IsCoCartesianEdge (cylinder f).proj (((cylinder f).pullMap (zeroPart τ).ι).app _ a) ↔
      IsCoCartesianEdge F.proj ((cylinderZeroIso f).totalMap.app _ a) :=
  (isCoCartesianEdge_app_iff_of_isPullback (isCoCartesianFamily_cylinder hF hG hf)
    (isPullback_pullMap _ _) a).trans
    (isCoCartesianEdge_app_iff_of_isPullback hF (isPullback_cylinderZeroIso f) a).symm

/-- The map to the target preserves coCartesian edges. -/
theorem isCoCartesianEdge_cylinderToTarget {t : (cylinder f).total _⦋1⦌}
    (ht : IsCoCartesianEdge (cylinder f).proj t) :
    IsCoCartesianEdge G.proj ((cylinderToTarget f).totalMap.app _ t) := by
  obtain ⟨e, he₁, hep, he, hetop⟩ := exists_isCoCartesianEdge_cylinder hF hG hf
    ((cylinder f).total.δ 1 t) ((cylinder f).proj.app _ t) (δ_naturality_apply _ _ _).symm
  exact isCoCartesianEdge_app_of_same_source (isCoCartesianFamily_cylinder hF hG hf) hG _
    (Family.Hom.totalMap_proj _) he ht he₁ hep hetop

/-- An edge that does not lie over `0` is coCartesian in the cylinder exactly when its component in
the target is. -/
theorem isCoCartesianEdge_cylinder_iff_of_notMem {t : (cylinder f).total _⦋1⦌}
    (h0 : (cylinder f).proj.app _ t ∉ (zeroPart τ).obj (op ⦋1⦌)) :
    IsCoCartesianEdge (cylinder f).proj t ↔
      IsCoCartesianEdge G.proj ((cylinderToTarget f).totalMap.app _ t) :=
  ⟨isCoCartesianEdge_cylinderToTarget hF hG hf, fun h =>
    isCoCartesianEdge_cylinder_of h fun a ha => absurd (by rw [← ha]; exact a.1.2) h0⟩

end InfinityCat.Straightening
