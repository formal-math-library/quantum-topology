/-
The skeins of a bordered surface are those of the capped surface without the centres of the discs.
-/
import Canon.Bridge.Proofs.QuantumRep.OpensMap
import Canon.Lemmas.FurtherNotions.Proofs.CappedBoundary.Squeeze
import Canon.Lemmas.Skein.InteriorModule
import Canon.Lemmas.QuantumRep.Thickened

/-!
# The skein module of a capped surface without the centres

A bordered surface lies in the closed surface obtained by capping it with discs, and misses the
centres of the discs.  These centres and the marked points of the bordered surface are the marked
points of the closed surface.  The inclusion of the thickened surfaces without the marked points
induces an isomorphism of skein modules.

## Main definitions and results

* `FurtherNotions.CappedBoundary.cappedPoints κ C`: the marked points of the closed surface.
* `FurtherNotions.CappedBoundary.capMap κ C`: the thickened inclusion.
* `FurtherNotions.CappedBoundary.exists_inverse_embedding`: it induces an isomorphism, whose inverse is
  also induced by an embedding.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff
open QuantumRep

noncomputable section

namespace FurtherNotions.CappedBoundary

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] {n : ℕ}
  (κ : Capping S X n) (C : Set S)

/-- The centres of the discs are finitely many. -/
theorem finite_centres : κ.centres.Finite := finite_range _

/-- The bordered surface misses the centres of the discs. -/
theorem map_notMem_centres (x : S) : κ.map x ∉ κ.centres := by
  rintro ⟨i, hi⟩
  have h := κ.one_le_norm_of_eq (x := x) (i := i) (z := 0) hi.symm
  rw [norm_zero] at h
  exact absurd h (by norm_num)

/-- The marked points of the capped surface are the centres of the discs and the marked points of
the bordered surface. -/
def cappedPoints : Set X := κ.centres ∪ κ.map '' C

variable {C} in
/-- Finitely many marked points of the bordered surface give finitely many of the capped one. -/
theorem finite_cappedPoints (hC : C.Finite) : (cappedPoints κ C).Finite :=
  (finite_centres κ).union (hC.image _)

variable [T2Space X] [CompactSpace S]

/-- The closure of the set of the marked points of the capped surface. -/
theorem closure_cappedPoints : closure (cappedPoints κ C) = κ.centres ∪ κ.map '' closure C := by
  rw [cappedPoints, closure_union, (finite_centres κ).isClosed.closure_eq,
    κ.isClosedEmbedding_map.isClosedMap.closure_image_eq_of_continuous κ.contMDiff_map.continuous]

/-- The bordered surface without the marked points lies in the capped surface without them. -/
theorem map_mem_punctured_iff {x : S} :
    κ.map x ∈ punctured (cappedPoints κ C) ↔ x ∈ punctured C := by
  rw [mem_punctured, mem_punctured, closure_cappedPoints, mem_union, κ.injective_map.mem_set_image,
    or_iff_right (map_notMem_centres κ x)]

/-- The bordered surface in the capped surface without the marked points, thickened. -/
def capMap : punctured C × ℝ → punctured (cappedPoints κ C) × ℝ :=
  Prod.map (opensMap _ _ κ.map fun x => (map_mem_punctured_iff κ C).2 x.2) id

variable [IsManifold (𝓡∂ 2) ∞ S] [IsManifold (𝓡 2) ∞ X]
  {o : Manifold.Orientation (𝓡∂ 2) S} {o' : Manifold.Orientation (𝓡 2) X}

/-- The thickened inclusion is smooth, injective and preserves the orientation. -/
theorem capMap_spec (hκ : o.Preserves o' κ.map) :
    ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (capMap κ C) ∧
      Injective (capMap κ C) ∧
      (Skein.thickenedOrientation (o.restrictOpens (punctured C))).Preserves
        (Skein.thickenedOrientation (o'.restrictOpens (punctured (cappedPoints κ C))))
        (capMap κ C) :=
  ⟨(contMDiff_opensMap κ.contMDiff_map _).prodMap contMDiff_id,
    (injective_opensMap κ.injective_map _).prodMap injective_id,
    Skein.preserves_prodMap_id_of_contMDiff (contMDiff_opensMap κ.contMDiff_map _)
      (preserves_opensMap κ.contMDiff_map hκ _)⟩

variable {C} [T2Space S]

/-- **The skein module.**  Let no marked point of a bordered surface lie in the planes about the
discs of a capping.  The thickened inclusion in the capped surface without the marked points induces
an isomorphism of skein modules.  The inverse isomorphism is induced by a smooth injective
orientation preserving map `ψ` over an injective map `G` of the capped surface which fixes the
marked points of the bordered surface. -/
theorem exists_inverse_embedding (hκ : o.Preserves o' κ.map)
    (hC : ∀ x ∈ closure C, ∀ i, κ.map x ∉ range (κ.disc i)) (A : ℂˣ) :
    ∃ (G : X → X) (ψ : punctured (cappedPoints κ C) × ℝ → punctured C × ℝ),
      ContinuousOn G κ.centresᶜ ∧ Injective G ∧ MapsTo G κ.centresᶜ (range κ.map) ∧
      (∀ x ∈ closure C, G (κ.map x) = κ.map x) ∧
      (∀ q, κ.map (ψ q).1 = G q.1 ∧ (ψ q).2 = q.2) ∧
      ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ ψ ∧ Injective ψ ∧
      (Skein.thickenedOrientation (o'.restrictOpens (punctured (cappedPoints κ C)))).Preserves
        (Skein.thickenedOrientation (o.restrictOpens (punctured C))) ψ ∧
      (∀ x, Skein.SkeinModule.map (Skein.thickenedOrientation (o.restrictOpens (punctured C)))
          (Skein.thickenedOrientation (o'.restrictOpens (punctured (cappedPoints κ C)))) ℂ A
          (capMap κ C) (Skein.SkeinModule.map
            (Skein.thickenedOrientation (o'.restrictOpens (punctured (cappedPoints κ C))))
            (Skein.thickenedOrientation (o.restrictOpens (punctured C))) ℂ A ψ x) = x) ∧
      Bijective (Skein.SkeinModule.map
        (Skein.thickenedOrientation (o.restrictOpens (punctured C)))
        (Skein.thickenedOrientation (o'.restrictOpens (punctured (cappedPoints κ C)))) ℂ A
        (capMap κ C)) := by
  obtain ⟨Φ, hΦs, hΦi, hΦc, hΦo, hΦl, hΦ0, hΦf, hΦ1⟩ := exists_squeeze κ o'
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  obtain ⟨hJ, hJi, hJo⟩ := capMap_spec κ C hκ
  have hfix : ∀ u, ∀ x ∈ closure C, Φ u (κ.map x) = κ.map x := fun u x hx => hΦf u _ (hC x hx)
  have hmem : ∀ y : X, y ∈ punctured (cappedPoints κ C) ↔
      y ∉ κ.centres ∧ ∀ x ∈ closure C, κ.map x ≠ y := fun y => by
    rw [mem_punctured, closure_cappedPoints, mem_union, not_or]
    simp only [mem_image, not_exists, not_and, ne_eq]
  have hY : ∀ y : punctured (cappedPoints κ C), (y : X) ∉ κ.centres := fun y => ((hmem y).1 y.2).1
  have hΦp : ∀ u, ∀ y : punctured (cappedPoints κ C), Φ u y ∈ punctured (cappedPoints κ C) :=
    fun u y => (hmem _).2 ⟨hΦc u y (hY y), fun x hx h =>
      ((hmem y).1 y.2).2 x hx (hΦi u ((hfix u x hx).trans h))⟩
  -- the squeeze of the surface without the marked points
  let G : ℝ → punctured (cappedPoints κ C) → punctured (cappedPoints κ C) := fun u y =>
    ⟨Φ u y, hΦp u y⟩
  have hGs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
      fun p : ℝ × punctured (cappedPoints κ C) => G p.1 p.2 := by
    refine (ContMDiff.subtypeVal_comp_iff (punctured (cappedPoints κ C)) _).1 fun p => ?_
    exact ContMDiffAt.comp (g := uncurry Φ) (f := fun q : ℝ × punctured (cappedPoints κ C) =>
      (q.1, (q.2 : X))) p (hΦs p.1 p.2 (hY p.2))
      (contMDiffAt_fst.prodMk (contMDiff_subtype_val.contMDiffAt.comp p contMDiffAt_snd))
  have hGu : ∀ u, ContMDiff (𝓡 2) (𝓡 2) ∞ (G u) := fun u =>
    hGs.comp (contMDiff_const.prodMk contMDiff_id)
  have hGi : ∀ u, Injective (G u) := fun u x y h => Subtype.ext (hΦi u (congrArg Subtype.val h))
  have hGo : ∀ u, (o'.restrictOpens (punctured (cappedPoints κ C))).Preserves
      (o'.restrictOpens (punctured (cappedPoints κ C))) (G u) := fun u y =>
    Skein.preservesAt_restrictOpens_of_comp ((hGu u).mdifferentiableAt hn)
      ((hΦo u y (hY y)).comp (o'.restrictOpens_preserves _ y)
        ((hΦl u y (hY y)).mdifferentiableAt hn) (contMDiff_subtype_val.mdifferentiableAt hn))
  -- the interior of the bordered surface in the surface without the marked points
  let V := Skein.interiorSubset (𝓡∂ 2) (punctured C)
  have : BoundarylessManifold (𝓡∂ 2) V := Skein.boundarylessManifold_interiorSubset
  let ι : punctured C → punctured (cappedPoints κ C) :=
    opensMap _ _ κ.map fun x => (map_mem_punctured_iff κ C).2 x.2
  have hι : ContMDiff (𝓡∂ 2) (𝓡 2) ∞ ι := contMDiff_opensMap κ.contMDiff_map _
  have hιo : (o.restrictOpens (punctured C)).Preserves
      (o'.restrictOpens (punctured (cappedPoints κ C))) ι :=
    preserves_opensMap κ.contMDiff_map hκ _
  let j : V → punctured (cappedPoints κ C) := ι ∘ Subtype.val
  have hj : ContMDiff (𝓡∂ 2) (𝓡 2) ∞ j := hι.comp contMDiff_subtype_val
  have hji : Injective j := (injective_opensMap κ.injective_map _).comp Subtype.val_injective
  have hjo : ((o.restrictOpens (punctured C)).restrictOpens V).Preserves
      (o'.restrictOpens (punctured (cappedPoints κ C))) j := fun v =>
    (hιo v).comp ((o.restrictOpens (punctured C)).restrictOpens_preserves V v)
      (hι.mdifferentiableAt hn) (contMDiff_subtype_val.mdifferentiableAt hn)
  have hjl : ∀ v, IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡 2) ∞ j v := fun v =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Filter.Eventually.of_forall fun w => hj w)
      ⟨Skein.injective_mfderiv_of_preservesAt (hjo v),
        Skein.surjective_mfderiv_of_preservesAt (hjo v)⟩
  have hGl : ∀ y, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (G 1) y := fun y =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Filter.Eventually.of_forall fun w => hGu 1 w)
      ⟨Skein.injective_mfderiv_of_preservesAt (hGo 1 y),
        Skein.surjective_mfderiv_of_preservesAt (hGo 1 y)⟩
  -- the squeeze as a diffeomorphism onto the interior
  have hex : ∀ y, ∃ v, j v = G 1 y := fun y => by
    obtain ⟨s, hs, hsy⟩ := hΦ1.subset (mem_image_of_mem _ (hY y))
    have hsC : s ∈ punctured C := (map_mem_punctured_iff κ C).1 (hsy ▸ hΦp 1 y)
    exact ⟨⟨⟨s, hsC⟩, ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val.2 hs⟩,
      Subtype.ext hsy⟩
  choose φ hφ using hex
  have hφi : Injective φ := fun x y h => hGi 1 (by rw [← hφ, ← hφ, h])
  have hφs : Surjective φ := fun v => by
    obtain ⟨x, hx, hxv⟩ := hΦ1.superset (mem_image_of_mem κ.map
      (ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val.1 v.2))
    have hxC : x ∈ punctured (cappedPoints κ C) := (hmem x).2 ⟨hx, fun c hc h => by
      have h1 : κ.map c = κ.map v := (hfix 1 c hc).symm.trans ((congrArg _ h).trans hxv)
      exact mem_punctured.1 v.1.2 (κ.injective_map h1 ▸ hc)⟩
    exact ⟨⟨x, hxC⟩, hji ((hφ _).trans (Subtype.ext hxv))⟩
  have hφl : IsLocalDiffeomorph (𝓡 2) (𝓡∂ 2) ∞ φ := fun y => by
    have : Nonempty V := ⟨φ y⟩
    have h1 : IsLocalDiffeomorphAt (𝓡 2) (𝓡∂ 2) ∞ (invFunOn j univ) (G 1 y) := by
      rw [← hφ y]
      exact Manifold.isLocalDiffeomorphAt_invFunOn isOpen_univ hji.injOn (mem_univ _) (hjl _)
    have h2 : IsLocalDiffeomorphAt (𝓡 2) (𝓡∂ 2) ∞ (invFunOn j univ ∘ G 1) y :=
      IsLocalDiffeomorphAt.comp (𝓡∂ 2) V (hGl y) h1
    rwa [show invFunOn j univ ∘ G 1 = φ from funext fun y' => hji
      ((invFunOn_eq ⟨φ y', mem_univ _, hφ y'⟩).trans (hφ y').symm)] at h2
  have hφo : (o'.restrictOpens (punctured (cappedPoints κ C))).Preserves
      ((o.restrictOpens (punctured C)).restrictOpens V) φ := fun y =>
    Manifold.Orientation.PreservesAt.of_comp_left (g := j) (hjo (φ y))
      (by rw [show j ∘ φ = G 1 from funext hφ]; exact hGo 1 y) (hj.mdifferentiableAt hn)
      ((hφl y).mdifferentiableAt hn)
  let D := hφl.diffeomorphOfBijective ⟨hφi, hφs⟩
  let Dt : (punctured (cappedPoints κ C) × ℝ)
      ≃ₘ^∞⟮(𝓡 2).prod 𝓘(ℝ, ℝ), (𝓡∂ 2).prod 𝓘(ℝ, ℝ)⟯ (V × ℝ) :=
    D.prodCongr (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞)
  have hDt : ⇑Dt = Prod.map φ id := rfl
  have hDo : (Skein.thickenedOrientation
      (o'.restrictOpens (punctured (cappedPoints κ C)))).Preserves
      (Skein.thickenedOrientation ((o.restrictOpens (punctured C)).restrictOpens V)) Dt :=
    Skein.preserves_prodMap_id_of_contMDiff hφl.contMDiff hφo
  -- the embedding of the surface without the centres in the bordered surface
  let v : V × ℝ → punctured C × ℝ := Prod.map Subtype.val id
  have hv : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ v :=
    contMDiff_subtype_val.prodMap contMDiff_id
  have hvi : Injective v := Subtype.val_injective.prodMap injective_id
  have hvo := Skein.preserves_prodMap_id_of_contMDiff (contMDiff_subtype_val (U := V) (I := 𝓡∂ 2))
    ((o.restrictOpens (punctured C)).restrictOpens_preserves V)
  have hvb : Bijective (Skein.SkeinModule.map
      (Skein.thickenedOrientation ((o.restrictOpens (punctured C)).restrictOpens V))
      (Skein.thickenedOrientation (o.restrictOpens (punctured C))) ℂ A v) :=
    Skein.SkeinAlgebra.bijective_mapAlgHom_interiorSubset
      (o.restrictOpens (punctured C)) ℂ A
  have hψ : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (v ∘ Dt) :=
    hv.comp Dt.contMDiff
  have hψi : Injective (v ∘ Dt) := hvi.comp Dt.injective
  have hψo : (Skein.thickenedOrientation
      (o'.restrictOpens (punctured (cappedPoints κ C)))).Preserves
      (Skein.thickenedOrientation (o.restrictOpens (punctured C))) (v ∘ Dt) := fun p =>
    (hvo (Dt p)).comp (hDo p) (hv.mdifferentiableAt hn) (Dt.contMDiff.mdifferentiableAt hn)
  have hψb : Bijective (Skein.SkeinModule.map
      (Skein.thickenedOrientation (o'.restrictOpens (punctured (cappedPoints κ C))))
      (Skein.thickenedOrientation (o.restrictOpens (punctured C))) ℂ A (v ∘ Dt)) := by
    rw [Skein.SkeinModule.map_comp hv hvi hvo Dt.contMDiff Dt.injective hDo]
    exact hvb.comp (Skein.SkeinModule.mapEquiv (R := ℂ) (A := A) Dt hDo).bijective
  -- the composite is isotopic to the identity
  have hid : ∀ x, Skein.SkeinModule.map
      (Skein.thickenedOrientation (o.restrictOpens (punctured C)))
      (Skein.thickenedOrientation (o'.restrictOpens (punctured (cappedPoints κ C)))) ℂ A
      (capMap κ C) (Skein.SkeinModule.map
        (Skein.thickenedOrientation (o'.restrictOpens (punctured (cappedPoints κ C))))
        (Skein.thickenedOrientation (o.restrictOpens (punctured C))) ℂ A (v ∘ Dt) x) =
      x := fun x => by
    have h01 := Skein.SkeinModule.map_eq_of_family (R := ℂ) (A := A)
      (o := Skein.thickenedOrientation (o'.restrictOpens (punctured (cappedPoints κ C))))
      (o' := Skein.thickenedOrientation (o'.restrictOpens (punctured (cappedPoints κ C))))
      (G := fun u => Prod.map (G u) (id : ℝ → ℝ))
      (ContMDiff.prodMk (hGs.comp (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd)))
        (contMDiff_snd.comp contMDiff_snd))
      (fun u _ => (hGi u).prodMap injective_id)
      fun u _ => Skein.preserves_prodMap_id_of_contMDiff (hGu u) (hGo u)
    have h0 : Prod.map (G 0) (id : ℝ → ℝ) = id :=
      funext fun p => Prod.ext (Subtype.ext (congrFun hΦ0 _)) rfl
    have h1 : Prod.map (G 1) (id : ℝ → ℝ) = capMap κ C ∘ (v ∘ Dt) :=
      funext fun p => Prod.ext (hφ p.1).symm rfl
    rw [h0, h1, Skein.SkeinModule.map_id, Skein.SkeinModule.map_comp hJ hJi hJo hψ hψi hψo] at h01
    exact (LinearMap.congr_fun h01 x).symm
  refine ⟨Φ 1, v ∘ Dt, fun x hx => ?_, hΦi 1, fun x hx => ?_, hfix 1,
    fun q => ⟨congrArg Subtype.val (hφ q.1), rfl⟩, hψ, hψi, hψo, hid, fun x y h => ?_,
    fun x => ⟨_, hid x⟩⟩
  · exact (ContMDiffAt.comp (g := uncurry Φ) (f := fun y : X => ((1 : ℝ), y)) x (hΦs 1 x hx)
      (contMDiffAt_const.prodMk contMDiffAt_id)).continuousAt.continuousWithinAt
  · obtain ⟨s, -, hs⟩ := hΦ1.subset (mem_image_of_mem _ hx)
    exact ⟨s, hs⟩
  obtain ⟨x, rfl⟩ := hψb.surjective x
  obtain ⟨y, rfl⟩ := hψb.surjective y
  rw [hid, hid] at h
  rw [h]

end FurtherNotions.CappedBoundary
