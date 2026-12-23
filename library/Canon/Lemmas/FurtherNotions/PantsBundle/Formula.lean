/-
Meyer's signature formula for surface bundles over the pair of pants.
-/
import Canon.Lemmas.BordismPresentation.Signature.Wall.Additive
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.RealSpan
import Canon.Lemmas.FurtherTheory.RhoInvariant.OrdinarySignature
import Canon.Lemmas.Manifold.CompactCohomologyOneFinite
import Canon.Lemmas.FurtherNotions.PantsBundle.Seam
import Canon.Lemmas.FurtherNotions.PantsBundle.Strip
import Canon.Lemmas.FurtherNotions.PantsBundle.Surface

/-!
# Meyer's signature formula

Let `E` be a surface bundle over the pair of pants with monodromies `f` and `h`.  Cut it along the
fibres over an arc between the two holes.  Every class relative to the boundary is a coboundary on
both parts, so the signature of `E` is minus the Maslov index, in the cohomology of the two fibres
at the ends of the arc, of the classes which come from the boundaries of the two parts and from the
arc.  These are the graphs of the two monodromies and the diagonal.

## Main results

* `FurtherNotions.PantsBundle.IsPantsBundle.isSignature_meyerFormSig`: the signature of the bundle is
  minus Meyer's signature of the two monodromies on the real cohomology of the fibre.
* `FurtherNotions.PantsBundle.IsPantsBundle.isSignature`: the same for their matrices on the homology of
  a connected fibre.
-/

open Set Function Module AlgebraicTopology BordismPresentation.SignatureLayer
open scoped Manifold ContDiff

noncomputable section

namespace BordismPresentation.SignatureLayer

/-- A subset carries the smaller ones. -/
theorem isCarriedBy_of_subset {X : Type} [TopologicalSpace X] {T D : Set X} (h : D ⊆ T) :
    IsCarriedBy T (⟨Subtype.val, continuous_subtype_val⟩ : C(D, X))
      (⟨Set.inclusion h, continuous_inclusion h⟩ : C(D, T)) :=
  ⟨⟨⟨Subtype.val, continuous_subtype_val⟩, fun x => x.2, rfl⟩, ContinuousMap.id T, fun _ _ => rfl⟩

/-- The cup product on the difference of two images of a cycle. -/
theorem cupOn_push_sub {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {w : singularChain X (1 + 1)} (hw : singularChainBoundary X (1 + 1) w = 0) (f g : C(X, Y))
    (h : singularChainBoundary Y (1 + 1)
      (singularChainPush (1 + 1) f w - singularChainPush (1 + 1) g w) = 0)
    (u v : singularCohomologyB ℝ Y ℝ 1) :
    cupOn h u v =
      cupOn hw (singularCohomologyB.map ℝ ℝ 1 f u) (singularCohomologyB.map ℝ ℝ 1 f v) -
        cupOn hw (singularCohomologyB.map ℝ ℝ 1 g u) (singularCohomologyB.map ℝ ℝ 1 g v) := by
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq u
  obtain ⟨ψ, rfl⟩ := singularCohomologyB.exists_mk_eq v
  have key : ∀ k : C(X, Y), Finsupp.linearCombination ℤ
      (cochainCupAux (LinearMap.mul ℝ ℝ) 1 1 (1 + 1) φ.1 ψ.1) (singularChainPush (1 + 1) k w) =
      cupOn hw (singularCohomologyB.map ℝ ℝ 1 k (Submodule.Quotient.mk φ))
        (singularCohomologyB.map ℝ ℝ 1 k (Submodule.Quotient.mk ψ)) := fun k => by
    rw [singularCohomologyB.map_mk, singularCohomologyB.map_mk, cupOn_mk,
      ← linearCombination_singularCochainMap_eq (R := ℝ)]
    exact congrArg (fun θ => Finsupp.linearCombination ℤ θ w)
      (singularCochainMap_cochainCupAux (R := ℝ) (LinearMap.mul ℝ ℝ) 1 1 (1 + 1) k φ.1 ψ.1)
  rw [cupOn_mk, map_sub, key, key]

/-- The cup product on a cycle depends only on its homology class. -/
theorem cupOn_eq_of_homologous {X : Type} [TopologicalSpace X] {w v : singularChain X (1 + 1)}
    (hw : singularChainBoundary X (1 + 1) w = 0) (hv : singularChainBoundary X (1 + 1) v = 0)
    (h : ∃ c, singularChainBoundary X (1 + 1 + 1) c = v - w) : cupOn hw = cupOn hv :=
  LinearMap.ext₂ fun x y => by
    obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq x
    obtain ⟨ψ, rfl⟩ := singularCohomologyB.exists_mk_eq y
    exact (linearCombination_eq_of_homologous
      (cochainCup_mem_singularCocycles (LinearMap.mul ℝ ℝ) φ.2 ψ.2) h).symm

end BordismPresentation.SignatureLayer

namespace FurtherNotions.PantsBundle

variable {F : Type} [TopologicalSpace F] [T2Space F] [CompactSpace F] [Nonempty F]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F]
  {E : Type} [TopologicalSpace E] [T2Space E] [CompactSpace E]
  [ChartedSpace (EuclideanHalfSpace 4) E] [IsManifold (𝓡∂ 4) ∞ E]
  {oF : Manifold.Orientation (𝓡 2) F} {oE : Manifold.Orientation (𝓡∂ 4) E} {p : E → pants} {g : ℕ}
  {b : Module.Basis (Fin g ⊕ Fin g) ℤ
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of F))}

/-- **Meyer's signature formula on the cohomology of the fibre.**  The signature of a surface bundle
over the pair of pants with monodromies `f` and `h` is minus Meyer's signature of the actions of `f`
and `h` on the real cohomology of the fibre, which may have several components, with the cup product
as form. -/
theorem IsPantsBundle.isSignature_meyerFormSig {f h : F ≃ₜ F} (H : IsPantsBundle oF oE p f h)
    {v : singularChain F (1 + 1)} (hv : Manifold.IsFundamentalCycle oF v) :
    Manifold.IsSignature 1 oE (-LinearMap.BilinForm.meyerFormSig (cupOn hv.boundary_eq_zero)
      (cohomologyAction f) (cohomologyAction h)) := by
  have hp := H.exists_trivialization
  obtain ⟨e, he0, ho, hf, hh⟩ := H.exists_isMonodromy
  have hpc := continuous_of_trivialization hp
  obtain ⟨R, J, hRJ, hR⟩ := exists_isStripCoord hp e he0
  let z₀ : pants := ⟨3 * Complex.I, mem_pants_of_abs_re_le (by norm_num) (by norm_num)⟩
  let z₁ : pants := ⟨-(3 * Complex.I), mem_pants_of_abs_re_le (by norm_num) (by norm_num)⟩
  let η₀ : C(F, E) := ⟨fun y => J (z₀, y), hRJ.continuous_param.comp (by fun_prop)⟩
  let η₁ : C(F, E) := ⟨fun y => J (z₁, y), hRJ.continuous_param.comp (by fun_prop)⟩
  obtain ⟨z, a, b', s, c, w, hz, hw, hw0, hab, ha, hb', hs, hc, hsc, hΦ⟩ :=
    exists_seam hp hRJ hR ho (z₀ := z₀) (z₁ := z₁) rfl rfl (η₀ := η₀) (η₁ := η₁)
      (fun _ => rfl) fun _ => rfl
  set S := (𝓡∂ 4).boundary E with hS
  set A := leftPart p with hA
  set B := rightPart p with hB
  have hAo : IsOpen A := isOpen_leftPart hpc
  have hBo : IsOpen B := isOpen_rightPart hpc
  have hAB : A ∪ B = univ := leftPart_union_rightPart p
  have hSx : ∀ x, x ∈ S ↔ ‖(p x : ℂ)‖ = 3 ∨ ‖(p x : ℂ) + 1‖ = 1 / 2 ∨ ‖(p x : ℂ) - 1‖ = 1 / 2 :=
    mem_boundary_iff hp
  have hleft : ∀ x, ‖(p x : ℂ) + 1‖ = 1 / 2 → (p x : ℂ).re ≤ -(1 / 2) := fun x hx => by
    have h1 := (le_abs_self _).trans ((Complex.abs_re_le_norm ((p x : ℂ) + 1)).trans hx.le)
    rw [Complex.add_re, Complex.one_re] at h1
    linarith
  have hright : ∀ x, ‖(p x : ℂ) - 1‖ = 1 / 2 → 1 / 2 ≤ (p x : ℂ).re := fun x hx => by
    have h1 := (neg_le_abs _).trans ((Complex.abs_re_le_norm ((p x : ℂ) - 1)).trans hx.le)
    rw [Complex.sub_re, Complex.one_re] at h1
    linarith
  have h3 : ∀ x, ‖(p x : ℂ)‖ = 3 → (p x : ℂ).im = 0 → |(p x : ℂ).re| = 3 := fun x hx h0 => by
    rw [← hx, Complex.abs_re_eq_norm.2 h0]
  have hT : ∀ x, x ∈ S ∩ A ∩ B ↔ ‖(p x : ℂ)‖ = 3 ∧ |(p x : ℂ).re| < 1 / 4 := by
    refine fun x => ⟨fun ⟨⟨hx, hxA⟩, hxB⟩ => ⟨?_, abs_lt.2 ⟨hxB.1, hxA⟩⟩, fun ⟨hx, h1⟩ =>
      ⟨⟨(hSx x).2 (Or.inl hx), (abs_lt.1 h1).2⟩, (abs_lt.1 h1).1, fun h0 => ?_⟩⟩
    · rcases (hSx x).1 hx with h | h | h
      · exact h
      · linarith [hleft x h, hxB.1]
      · linarith [hright x h, show (p x : ℂ).re < 1 / 4 from hxA]
    · linarith [h3 x hx h0]
  have hDA : S ∩ A ∩ B ⊆ S ∩ A := inter_subset_left
  have hDB : S ∩ A ∩ B ⊆ S ∩ B := fun y hy => ⟨hy.1.1, hy.2⟩
  have hDF : S ∩ A ∩ B ⊆ A ∩ B := fun y hy => ⟨hy.1.2, hy.2⟩
  -- the fibres at the ends of the arc
  have hzT : ∀ z : pants, ((z : ℂ) = 3 * Complex.I ∨ (z : ℂ) = -(3 * Complex.I)) →
      ∀ y, J (z, y) ∈ S ∩ A ∩ B := by
    intro z hz y
    rw [hT, hRJ.proj_param z y (by rcases hz with h | h <;> simp [h])]
    rcases hz with h | h <;> simp [h]
  let j₀ : C(F, ↥(S ∩ A ∩ B)) := ⟨fun y => ⟨η₀ y, hzT _ (Or.inl rfl) y⟩,
    η₀.continuous.subtype_mk _⟩
  let j₁ : C(F, ↥(S ∩ A ∩ B)) := ⟨fun y => ⟨η₁ y, hzT _ (Or.inr rfl) y⟩,
    η₁.continuous.subtype_mk _⟩
  let Ψ : singularCohomologyB ℝ ↥(S ∩ A ∩ B) ℝ 1 →ₗ[ℝ]
      singularCohomologyB ℝ F ℝ 1 × singularCohomologyB ℝ F ℝ 1 :=
    (singularCohomologyB.map ℝ ℝ 1 j₀).prod (singularCohomologyB.map ℝ ℝ 1 j₁)
  have hΨ : Injective Ψ := (injective_iff_map_eq_zero _).2 fun a ha =>
    eq_zero_of_map_eq_zero hpc hRJ hT (z₀ := z₀) (z₁ := z₁) rfl rfl (fun _ => rfl) (fun _ => rfl)
      (congrArg Prod.fst ha) (congrArg Prod.snd ha)
  let ι : C(↥(S ∩ A ∩ B), E) := ⟨Subtype.val, continuous_subtype_val⟩
  let σ := singularChainPush (1 + 1) j₀ w - singularChainPush (1 + 1) j₁ w
  have hσ : singularChainBoundary ↥(S ∩ A ∩ B) (1 + 1) σ = 0 := by
    rw [map_sub, singularChainBoundary_singularChainPush, singularChainBoundary_singularChainPush,
      hw0, map_zero, map_zero, sub_zero]
  -- finite dimensions
  have hfin : FiniteDimensional ℝ (relativeCohomology ℝ E ℝ S (1 + 1)) := by
    have : SecondCountableTopology (EuclideanHalfSpace 4) :=
      inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 4) // 0 ≤ x 0})
    have : SecondCountableTopology E :=
      ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 4) E
    rw [hS, ← TopManifold.boundary_eq_modelBoundary]
    exact FurtherTheory.Rho.finiteDimensional_relativeCohomology_boundary
      TopManifold.IsTopologicalManifold.of_chartedSpace 1
  have hfinF : FiniteDimensional ℝ (singularCohomologyB ℝ F ℝ 1) :=
    singularCohomologyB.finite_one_of_compactSpace ℝ ℝ (𝓡 2) _
  have hfinD : FiniteDimensional ℝ (singularCohomologyB ℝ ↥(S ∩ A ∩ B) ℝ 1) :=
    FiniteDimensional.of_injective _ hΨ
  have hmid := sigPos_sub_sigNeg_exactClasses_eq_neg_maslovIndexB hz.2.1 hs hc hsc hAo hBo hAB hab
    ha hb' (isCarriedBy_of_subset hDA) (isCarriedBy_of_subset hDB) (isCarriedBy_of_subset hDF)
    (σ := σ) (fun d hd hd0 => by
      obtain ⟨d', rfl⟩ := exists_singularChainPush_eq_of_isEmbedding (f := ι)
        Topology.IsEmbedding.subtypeVal (c := d) (by
          rw [show range ι = S ∩ A ∩ B from Subtype.range_val]
          exact hd)
      refine ⟨d', singularChainPush_injective _ (f := ι) Subtype.val_injective ?_, fun θ _ => rfl⟩
      rw [← singularChainBoundary_singularChainPush, hd0, map_zero]) hσ
    (fun Φ h1 => by
      rw [hΦ Φ h1, map_sub, ← singularChainPush_comp, ← singularChainPush_comp, map_sub]
      rfl)
  -- every relative class is a coboundary on both parts
  have htop : exactClasses S A 1 ⊓ exactClasses S B 1 = ⊤ := eq_top_iff.2 fun a _ =>
    ⟨mem_exactClasses hp (c := -1) (Or.inr rfl)
      (fun x (hx : (p x : ℂ).re < 1 / 4) => by linarith) a,
      mem_exactClasses hp (c := 1) (Or.inl rfl) (fun x hx => by linarith [hx.1]) a⟩
  have hres : ∀ T : Submodule ℝ (relativeCohomology ℝ E ℝ S (1 + 1)), T = ⊤ →
      (sigPos ((cupForm hz.2.1).toQuadraticMap.restrict T) : ℤ) -
        sigNeg ((cupForm hz.2.1).toQuadraticMap.restrict T) =
      (sigPos (cupForm hz.2.1).toQuadraticMap : ℤ) - sigNeg (cupForm hz.2.1).toQuadraticMap := by
    rintro _ rfl
    have hs : Surjective (Submodule.subtype (⊤ : Submodule ℝ
        (relativeCohomology ℝ E ℝ S (1 + 1)))) := fun x => ⟨⟨x, trivial⟩, rfl⟩
    have hk : ((cupForm hz.2.1).toQuadraticMap.restrict ⊤).comp LinearMap.id =
        (cupForm hz.2.1).toQuadraticMap.comp (Submodule.subtype ⊤) := rfl
    rw [QuadraticForm.sigPos_eq_of_comp_eq surjective_id hs hk,
      QuadraticForm.sigNeg_eq_of_comp_eq surjective_id hs hk]
  rw [hres _ htop] at hmid
  -- the three spaces of classes of the fibre
  have hrange : ∀ {C : Set E} (hC : S ∩ A ∩ B ⊆ C)
      (L : Submodule ℝ (singularCohomologyB ℝ F ℝ 1 × singularCohomologyB ℝ F ℝ 1)),
      (∀ u v, (∃ a : singularCohomologyB ℝ C ℝ 1,
        singularCohomologyB.map ℝ ℝ 1
          ((⟨Set.inclusion hC, continuous_inclusion hC⟩ : C(↥(S ∩ A ∩ B), C)).comp j₀) a = u ∧
        singularCohomologyB.map ℝ ℝ 1
          ((⟨Set.inclusion hC, continuous_inclusion hC⟩ : C(↥(S ∩ A ∩ B), C)).comp j₁) a = v) ↔
          (u, v) ∈ L) →
      (LinearMap.range (singularCohomologyB.map ℝ ℝ 1
        (⟨Set.inclusion hC, continuous_inclusion hC⟩ : C(↥(S ∩ A ∩ B), C)))).map Ψ = L := by
    intro C hC L hL
    rw [← LinearMap.range_comp]
    ext ⟨u, v⟩
    rw [← hL, LinearMap.mem_range]
    refine exists_congr fun a => ?_
    rw [singularCohomologyB.map_comp, singularCohomologyB.map_comp]
    exact Prod.mk_inj
  have hR0 : ∀ x, p x = origin → R x = (e x).2 := hR.self_of_nhds
  have r₁ := hrange hDA (LinearMap.range
    ((singularCohomologyB.map ℝ ℝ 1 (f : C(F, F))).prod LinearMap.id)) fun u v => by
    refine (exists_side_class_iff hp hRJ hR0 (c := -1) (Or.inr rfl) (f := (f : C(F, F)))
      (by simpa using hf) (T := S ∩ A) (fun x hx h0 => ⟨(hSx x).2 (Or.inl hx), ?_⟩)
      (fun x hx => ?_) (fun x hx => ?_) (z₀ := z₀) (z₁ := z₁) ?_ ?_ (fun _ => rfl) (fun _ => rfl)
      u v).trans ?_
    · show (p x : ℂ).re < 1 / 4
      linarith
    · linarith [show (p x : ℂ).re < 1 / 4 from hx.2]
    · refine ((hSx x).1 hx.1).imp_right fun h1 => h1.elim (fun h1 => by simpa using h1) fun h1 => ?_
      linarith [hright x h1, show (p x : ℂ).re < 1 / 4 from hx.2]
    · simp [z₀]
    · simp [z₁]
    · exact ⟨fun h1 => ⟨v, Prod.ext h1.symm rfl⟩, fun ⟨w, hw⟩ => by
        obtain ⟨rfl, rfl⟩ := Prod.mk_inj.1 hw
        rfl⟩
  have r₂ := hrange hDB (LinearMap.range
    (LinearMap.id.prod (singularCohomologyB.map ℝ ℝ 1 (h : C(F, F))))) fun u v => by
    refine (exists_congr fun a => and_comm).trans ((exists_side_class_iff hp hRJ hR0 (c := 1)
      (Or.inl rfl) (f := (h : C(F, F)))
      (by simpa using hh) (T := S ∩ B) (fun x hx h0 => ⟨(hSx x).2 (Or.inl hx), ?_, fun h1 => ?_⟩)
      (fun x hx => ?_) (fun x hx => ?_) (z₀ := z₁) (z₁ := z₀) ?_ ?_ (fun _ => rfl) (fun _ => rfl)
      v u).trans ?_)
    · linarith
    · have h2 := h3 x hx h1
      rw [abs_of_nonneg (by linarith)] at h2
      linarith
    · linarith [hx.2.1]
    · refine ((hSx x).1 hx.1).imp_right fun h1 => h1.elim (fun h1 => ?_) fun h1 => by simpa using h1
      linarith [hleft x h1, hx.2.1]
    · simp [z₁]
    · simp [z₀]
    · exact ⟨fun h1 => ⟨u, Prod.ext rfl h1.symm⟩, fun ⟨w, hw⟩ => by
        obtain ⟨rfl, rfl⟩ := Prod.mk_inj.1 hw
        rfl⟩
  have r₃ := hrange hDF (LinearMap.range (LinearMap.id.prod LinearMap.id)) fun u v => by
    refine (exists_strip_class_iff hRJ (V := A ∩ B)
      (fun x hx => abs_le.2 ⟨hx.2.1.le, le_of_lt hx.1⟩)
      (fun x hx h1 => ⟨(abs_lt.1 hx).2, (abs_lt.1 hx).1, h1⟩) (z₀ := z₀) (z₁ := z₁) rfl rfl
      (fun _ => rfl) (fun _ => rfl) u v).trans ?_
    exact ⟨fun h1 => ⟨u, Prod.ext rfl h1⟩, fun ⟨w, hw⟩ => by
      obtain ⟨rfl, rfl⟩ := Prod.mk_inj.1 hw
      rfl⟩
  rw [← LinearMap.BilinForm.maslovIndexB_map (β := edgeForm hw0)
    (fun u v => (cupOn_push_sub hw0 j₀ j₁ hσ u v).symm)
    (fun v hv => hΨ (hv.trans (map_zero Ψ).symm) ▸ Submodule.zero_mem _),
    r₁, r₂, r₃, maslovIndexB_edgeForm f h hw0,
    cupOn_eq_of_homologous hw0 hv.boundary_eq_zero (hw.exists_boundary_eq_sub hv)] at hmid
  exact isSignature_of_cupForm (m := 1 + 1) rfl hz hmid

/-- **Meyer's signature formula.**  The signature of a surface bundle over the pair of pants with
monodromies `f` and `h` is minus Meyer's signature of the matrices of `f` and `h` on the first
homology of the fibre in a symplectic basis. -/
theorem IsPantsBundle.isSignature (f h : Surface.homeoGroup oF (∅ : Set F))
    (H : IsPantsBundle oF oE p (f : F ≃ₜ F) (h : F ≃ₜ F)) (hb : Surface.IsSymplecticBasis oF b) :
    Manifold.IsSignature 1 oE
      (-Surface.HomeoMod.homologySignature oF b
        (Surface.HomeoMod.mk f, Surface.HomeoMod.mk h)) := by
  obtain ⟨v, hv⟩ := Manifold.exists_isFundamentalCycle_of_compactSpace oF (n := 1 + 1) (by simp)
  rw [homologySignature_eq_meyerFormSig (hw := hv.boundary_eq_zero) hv hb]
  exact H.isSignature_meyerFormSig hv

end FurtherNotions.PantsBundle
