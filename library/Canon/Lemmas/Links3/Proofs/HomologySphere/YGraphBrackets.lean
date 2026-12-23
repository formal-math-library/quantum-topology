import Canon.Lemmas.Links3.Proofs.HomologySphere.YGraphModel
import Canon.Lemmas.Manifold3.YBracketExists
import Canon.Manifold3.YGraphSum

/-!
# Alternating sums of families of Y-graphs

`Canon.yGraphBrackets R d` is the set of the alternating sums of the families of `d` disjoint
Y-graphs in integral homology spheres, in the free module on the classes of homology spheres; a
Y-graph is there an embedding of the standard handlebody of genus three.  `Manifold3.IsYGraphSum`
is the alternating sum of a family of disjoint Y-graphs in any closed oriented 3-manifold, in the
free module on the classes of all closed oriented 3-manifolds; a Y-graph is there an embedded
surface.  In integral homology spheres the two agree.

## Main results

* `Published3.Links.toClosedClass`: the class of a homology sphere among all closed oriented
  3-manifolds.
* `Published3.Links.mem_yGraphBrackets_iff_exists_isYGraphSum`: the alternating sums agree.
-/

open Set Function Clasper
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links

variable {R : Type} [CommRing R] {d : ℕ}
  {θ : Bool × Fin 3 → Circle × ℂ → EuclideanSpace ℝ (Fin 3)} {π : Bool × Fin 3 ≃ Bool × Fin 3}
  {J : EuclideanSpace ℝ (Fin 3) → ℝ × ℂ} {K : ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}

/-- The alternating sum of a family of embedded surfaces in a homology sphere is the alternating sum
of a family of embedded handlebodies. -/
theorem lmapDomain_mem_yGraphBrackets (h : YGraphModel θ π J K)
    {M : BordismB.ClosedOrientedManifold 3}
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier)
    {S : Fin d → GraphClasper M.orientation (∅ : Set M.carrier)}
    {κ : ∀ i, Fin (S i).numEdges × Bool → ℝ × ℂ → M.carrier}
    {x : Manifold3.HomologySphereClass →₀ R} (hx : Manifold3.IsYBracket R S κ x) :
    Finsupp.lmapDomain R R Manifold3.HomologySphereClass.otherEquiv x ∈
      Canon.yGraphBrackets R d := by
  classical
  obtain ⟨U, W, hW, hS, hU, hsurg, rfl⟩ := hx
  have hθ := h.standard
  choose F σ s hFinj hF hFo hFU hFκ using fun i => (hS i).2.exists_flatYModel (hS i).1
  let e : Fin d → EuclideanSpace ℝ (Fin 3) → M.carrier := fun i => F i ∘ J
  let τ : Fin d × Bool × Fin 3 → Circle × ℂ → M.carrier := fun c => e c.1 ∘ θ c.2
  have he : Canon.IsYGraphFamily M.orientation.toOther e := by
    refine ⟨fun i => isYGraph_of_preservesAt ((hFinj i).comp h.injOn_J h.mapsTo_J)
      ((hF i).comp h.contMDiffOn_J h.mapsTo_J) fun p hp => ?_, fun i j hij => ?_⟩
    · exact Manifold.Orientation.PreservesAt.comp (hFo i _ (h.mapsTo_J hp)) (h.preservesAt_J p hp)
        (((hF i).contMDiffAt (isOpen_flatYDomain.mem_nhds (h.mapsTo_J hp))).mdifferentiableAt
          (by simp))
        ((h.contMDiffOn_J.contMDiffAt (Canon.isOpen_yGraphDomain.mem_nhds hp)).mdifferentiableAt
          (by simp))
    · refine (hU hij).mono ?_ ?_ <;>
        · rw [← hFU, image_comp]
          exact image_mono h.mapsTo_J.image_subset
  refine ⟨Canon.OrientedHomologySphere.ofBundled M hM, e, τ,
    fun T => Canon.OrientedHomologySphere.ofBundled (W T) (hW T),
    ⟨he, θ, hθ, fun _ _ => rfl⟩, fun T => ?_,
    Manifold3.HomologySphereClass.lmapDomain_otherEquiv_sum R W hW⟩
  -- the solid tori of the subfamily, numbered as the tubes
  obtain ⟨ψ₀, f₀, g₀⟩ := (hsurg T).isFramedSurgery
  let ε : {c : Fin d × Bool × Fin 3 // c.1 ∈ T} ≃ Σ i : T, Fin (S i).numEdges × Bool :=
    { toFun := fun c => ⟨⟨c.1.1, c.2⟩, σ c.1.1 (π c.1.2)⟩
      invFun := fun p => ⟨(p.1.1, π.symm ((σ p.1.1).symm p.2)), p.1.2⟩
      left_inv := fun c => by simp
      right_inv := fun ⟨i, x⟩ => by simp }
  have g₁ := g₀.reindex ε
  let ρ : {c : Fin d × Bool × Fin 3 // c.1 ∈ T} →
      (Circle × ℂ) ≃ₘ⟮(𝓡 1).prod 𝓘(ℝ, ℂ), (𝓡 1).prod 𝓘(ℝ, ℂ)⟯ (Circle × ℂ) := fun c =>
    if s c.1.1 (π c.1.2) then Canon.tubeReversal else Diffeomorph.refl _ _ _
  have hρ : ∀ c, ρ c = Canon.tubeReversal ∨ ρ c = Diffeomorph.refl _ _ _ := fun c => by
    by_cases h : s c.1.1 (π c.1.2) <;> simp [ρ, h]
  have hρ0 : ∀ c q, (ρ c q).2 = 0 ↔ q.2 = 0 := fun c q => by
    rcases hρ c with h | h <;> simp [h, Canon.tubeReversal_apply]
  have hρr : ∀ c (T : Circle × ℂ → M.carrier), range (T ∘ ρ c) = range T := fun c T =>
    (ρ c).surjective.range_comp T
  have hl : Canon.IsFramedLinkTubes M.orientation.toOther fun c =>
      ((tubeCircleForm fun p : Σ i : T, Fin (S i).numEdges × Bool => κ p.1 p.2) ∘ ε) c ∘ ρ c := by
    refine ⟨fun c => ?_, fun a b hab => ?_, g₁.link.finite⟩
    · rcases hρ c with h | h <;> rw [h]
      · exact (g₁.link.tube c).comp_tubeReversal
      · exact g₁.link.tube c
    · simp only [hρr]
      exact g₁.link.disjoint hab
  have g₂ := g₁.precomp ρ ρ hl hρ0 hρ0 fun c q hq => by
    rcases hρ c with h | h <;> rw [h]
    · exact Canon.tubeReversal_exchangeCircles hq
    · rfl
  have hτ : Canon.IsFramedLinkTubes M.orientation.toOther
      fun c : {c : Fin d × Bool × Fin 3 // c.1 ∈ T} => τ c := by
    refine ⟨fun c => (hθ.1 c.1.2).1.1.comp_of_subset (hθ.1 c.1.2).2
      (fun p hp q hq h => congrArg Subtype.val ((he.yGraph c.1.1).isOpenEmbedding.injective
        (a₁ := ⟨p, hp⟩) (a₂ := ⟨q, hq⟩) h))
      (he.yGraph c.1.1).isLocalDiffeomorphAt (he.yGraph c.1.1).orientation,
      fun a b hab => ?_, inferInstance⟩
    show Disjoint (range (e a.1.1 ∘ θ a.1.2)) (range (e b.1.1 ∘ θ b.1.2))
    rw [range_comp, range_comp]
    by_cases h1 : a.1.1 = b.1.1
    · rw [h1]
      refine disjoint_image_image fun p hp q hq e' => ?_
      exact (hθ.2 fun h => hab (Subtype.ext (Prod.ext h1 h))).ne_of_mem hp hq
        (congrArg Subtype.val ((he.yGraph b.1.1).isOpenEmbedding.injective
          (a₁ := ⟨p, (hθ.1 _).2 hp⟩) (a₂ := ⟨q, (hθ.1 _).2 hq⟩) e'))
    · exact (he.disjoint h1).mono (image_mono (hθ.1 _).2) (image_mono (hθ.1 _).2)
  obtain ⟨_, g₃⟩ := g₂.of_germ hτ (δ := fun _ => 1) (fun _ => one_pos) fun c q hq => by
    show F c.1.1 (J (θ c.1.2 q)) =
      κ c.1.1 (σ c.1.1 (π c.1.2)) (Complex.arg ((ρ c q).1 : ℂ), (ρ c q).2)
    have hq' : ‖(ρ c q).2‖ ≤ 1 := by
      rcases hρ c with h | h <;> simp [h, Canon.tubeReversal_apply, hq.le]
    rw [h.J_tube, hFκ _ _ _ _ hq', tubeCircleForm]
    congr 1
    by_cases h : s c.1.1 (π c.1.2)
    · simp only [h, ρ, if_true, Canon.tubeReversal_apply]
      simp only [Clasper.turn, if_true, turnOver, Complex.conj_conj]
      refine flatYTube_eq_of_exp_eq _ ?_ _
      rw [Circle.exp_neg, Circle.exp_arg, Circle.exp_arg, inv_inv]
    · simp [h, ρ, Clasper.turn]
  exact ⟨_, _, g₃⟩

/-- The alternating sum of a family of embedded handlebodies in a homology sphere is the alternating
sum of a family of embedded surfaces. -/
theorem exists_isYBracket_of_mem_yGraphBrackets (h : YGraphModel θ π J K)
    {y : Canon.HomologySphereClass →₀ R} (hy : y ∈ Canon.yGraphBrackets R d) :
    ∃ (M : BordismB.ClosedOrientedManifold 3)
      (S : Fin d → GraphClasper M.orientation (∅ : Set M.carrier))
      (κ : ∀ i, Fin (S i).numEdges × Bool → ℝ × ℂ → M.carrier)
      (x : Manifold3.HomologySphereClass →₀ R),
      Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier ∧ Manifold3.IsYBracket R S κ x ∧
        Finsupp.lmapDomain R R Manifold3.HomologySphereClass.otherEquiv x = y := by
  classical
  obtain ⟨P, e, τ, N, ⟨he, θ', hθ', hτ⟩, hsurg, rfl⟩ := hy
  let M := BordismB.ClosedOrientedManifold.ofOther P.toClosedOrientedManifold
  let W := fun T => BordismB.ClosedOrientedManifold.ofOther (N T).toClosedOrientedManifold
  have hW := fun T => Canon.OrientedHomologySphere.isIntegralHomologySphere_ofOther (N T)
  let F : Fin d → ℝ × ℂ → M.carrier := fun i => e i ∘ K
  have hej : ∀ i, InjOn (e i) Canon.yGraphDomain := fun i p hp q hq h =>
    congrArg Subtype.val ((he.yGraph i).isOpenEmbedding.injective (a₁ := ⟨p, hp⟩) (a₂ := ⟨q, hq⟩) h)
  have heo : ∀ i, ∀ p ∈ Canon.yGraphDomain,
      (Manifold.Orientation.euclidean 3).PreservesAt M.orientation (e i) p := fun i p hp => by
    refine ((Manifold.Orientation.euclidean 3).preservesAt_iff_other M.orientation (e i) p).2 ?_
    show Canon.PreservesOrientation _ ((Manifold.Orientation.euclidean 3).toOther.orient p) _
    rw [Manifold.Orientation.toOther_euclidean]
    exact (he.yGraph i).orientation p hp
  choose G σ hG hκ using fun i => exists_isYGraph_isSurgeryTube (o := M.orientation) (J := F i)
    ((hej i).comp h.injOn_K h.mapsTo_K)
    (fun y hy => (((he.yGraph i).isLocalDiffeomorphAt _
      (h.mapsTo_K hy)).contMDiffAt.comp_contMDiffWithinAt y (h.contMDiffOn_K y hy)))
    fun y hy => Manifold.Orientation.PreservesAt.comp (heo i _ (h.mapsTo_K hy))
      (h.preservesAt_K y hy)
      (((he.yGraph i).isLocalDiffeomorphAt _ (h.mapsTo_K hy)).mdifferentiableAt (by simp))
      ((h.contMDiffOn_K.contMDiffAt (isOpen_flatYDomain.mem_nhds hy)).mdifferentiableAt (by simp))
  refine ⟨M, G, fun i x => F i ∘ flatYTube (σ i x), _,
    Canon.OrientedHomologySphere.isIntegralHomologySphere_ofOther P,
    ⟨fun i => F i '' flatYDomain, W, hW, fun i => ⟨hG i, hκ i⟩, fun i j hij => ?_, fun T => ?_,
    rfl⟩, Manifold3.HomologySphereClass.lmapDomain_otherEquiv_sum R W hW⟩
  · refine (he.disjoint hij).mono ?_ ?_ <;>
      · exact image_subset_iff.2 fun y hy => mem_image_of_mem _ (h.mapsTo_K hy)
  · -- pass to the standard tubes that are the images of the solid tori
    have hT : Canon.IsYGraphFamily P.orientation fun i : T => e i :=
      ⟨fun i => he.yGraph i, fun a b hab => he.disjoint fun h => hab (Subtype.ext h)⟩
    let ε : {c : Fin d × Bool × Fin 3 // c.1 ∈ T} ≃ T × Bool × Fin 3 :=
      { toFun := fun c => (⟨c.1.1, c.2⟩, c.1.2)
        invFun := fun c => ⟨(c.1.1, c.2), c.1.2⟩
        left_inv := fun c => rfl
        right_inv := fun c => rfl }
    obtain ⟨ψ₀, f₀, g₀⟩ := hsurg T
    have h₁ : Canon.IsFramedSurgery P.orientation (N T).orientation
        fun x : T × Bool × Fin 3 => e x.1 ∘ θ' x.2 := by
      have g₁ := g₀.reindex ε.symm
      rw [show (fun c : {c : Fin d × Bool × Fin 3 // c.1 ∈ T} => τ c) ∘ ε.symm =
        fun x : T × Bool × Fin 3 => e x.1 ∘ θ' x.2 from funext fun x => hτ _ _] at g₁
      exact ⟨_, _, g₁⟩
    have h₂ := (hT.isFramedSurgery_standardTubes hθ' h.standard h₁).reindex
      (show (Σ i : T, Fin (G i).numEdges × Bool) ≃ T × Bool × Fin 3 from
        { toFun := fun p => (p.1, π.symm (σ p.1 p.2))
          invFun := fun x => ⟨x.1, (σ x.1).symm (π x.2)⟩
          left_inv := fun ⟨i, x⟩ => by simp
          right_inv := fun x => by simp })
    have h₃ := isTubeSurgery_of_isFramedSurgery (oM := M.orientation) (oN := (W T).orientation) h₂
    convert h₃ using 1
    funext p q
    show e p.1 (K (flatYTube (σ p.1 p.2) q)) =
      e p.1 (θ (π.symm (σ p.1 p.2)) (Circle.exp q.1, q.2))
    rw [h.tube_eq, π.apply_symm_apply, tubeCircleForm]
    refine congrArg (e p.1 ∘ K) (flatYTube_eq_of_exp_eq _ ?_ _).symm
    rw [Circle.exp_arg]

/-- The class among all closed oriented 3-manifolds, up to orientation-preserving diffeomorphism, of
a class of oriented integral homology spheres up to orientation-preserving homeomorphism. -/
def toClosedClass (c : Canon.HomologySphereClass) : Manifold3.ClosedManifoldClass :=
  Quot.map Subtype.val (fun _ _ h => h) (Manifold3.HomologySphereClass.otherEquiv.symm c)

/-- The class of an oriented homology sphere goes to the class of the same manifold. -/
theorem toClosedClass_toClass (P : Canon.OrientedHomologySphere) :
    toClosedClass P.toClass = Manifold3.ClosedManifoldClass.mk
      (BordismB.ClosedOrientedManifold.ofOther P.toClosedOrientedManifold) :=
  rfl

/-- Orientation-preserving diffeomorphism is an equivalence relation on the closed oriented
3-manifolds. -/
theorem equivalence_diffeomorphic :
    Equivalence fun M N : BordismB.ClosedOrientedManifold 3 =>
      M.orientation.Diffeomorphic N.orientation where
  refl M := ⟨Diffeomorph.refl _ _ _, M.orientation.preserves_diffeomorph_refl⟩
  symm := fun ⟨f, hf⟩ => ⟨f.symm, hf.diffeomorph_symm⟩
  trans := fun ⟨f, hf⟩ ⟨g, hg⟩ => ⟨f.trans g, hf.diffeomorph_trans hg⟩

/-- Homology spheres with the same class among all closed oriented 3-manifolds have the same class
among the homology spheres. -/
theorem injective_toClosedClass : Injective toClosedClass := by
  refine Injective.comp (g := Quot.map Subtype.val fun _ _ h => h) (fun a b h => ?_)
    Manifold3.HomologySphereClass.otherEquiv.symm.injective
  induction a using Quot.ind with | _ M => ?_
  induction b using Quot.ind with | _ N => ?_
  exact Quot.sound (equivalence_diffeomorphic.eqvGen_iff.1 (Quot.eqvGen_exact h))

/-- **The alternating sums of families of Y-graphs agree.**  An element `x` of the free module on
the classes of homology spheres is the alternating sum of a family of `d` disjoint Y-graphs in the
sense of `Canon` exactly when its image in the free module on the classes of all closed oriented
3-manifolds is the alternating sum, in the sense of `Manifold3.IsYGraphSum`, of a family of `d`
disjoint Y-graphs in an integral homology sphere. -/
theorem mem_yGraphBrackets_iff_exists_isYGraphSum (R : Type) [CommRing R] (d : ℕ)
    (x : Canon.HomologySphereClass →₀ R) :
    x ∈ Canon.yGraphBrackets R d ↔ ∃ (M : BordismB.ClosedOrientedManifold 3)
      (S : Fin d → GraphClasper M.orientation (∅ : Set M.carrier))
      (κ : ∀ i, Fin (S i).numEdges × Bool → ℝ × ℂ → M.carrier),
      Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier ∧
        Manifold3.IsYGraphSum R S κ (x.mapDomain toClosedClass) := by
  obtain ⟨θ, J, K, h⟩ := exists_yGraphModel
  have hmap : ∀ (W : Finset (Fin d) → BordismB.ClosedOrientedManifold 3)
      (hW : ∀ s, Manifold3.IsIntegralHomologySphere (𝓡 3) (W s).carrier),
      (Finsupp.lmapDomain R R Manifold3.HomologySphereClass.otherEquiv (∑ s : Finset (Fin d),
        (-1 : R) ^ s.card • Finsupp.single (Manifold3.HomologySphereClass.mk (W s) (hW s))
          1)).mapDomain toClosedClass = ∑ s : Finset (Fin d),
        (-1 : R) ^ s.card • Finsupp.single (Manifold3.ClosedManifoldClass.mk (W s)) 1 :=
    fun W hW => by
      rw [Manifold3.HomologySphereClass.lmapDomain_otherEquiv_sum, Canon.surgeryAlternatingSum,
        Finsupp.mapDomain_finsetSum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finsupp.mapDomain_single, Finsupp.smul_single_one]
      rfl
  constructor
  · intro hx
    obtain ⟨M, S, κ, _, hM, ⟨U, W, hW, hS, hU, hT, rfl⟩, rfl⟩ :=
      exists_isYBracket_of_mem_yGraphBrackets h hx
    exact ⟨M, S, κ, hM, U, W, hS, hU, hT, hmap W hW⟩
  · rintro ⟨M, S, κ, hM, U, W, hS, hU, hT, hx⟩
    have hW := fun s =>
      (Manifold3.yEquivalent_isTubeSurgery_subfamily hS hU hT s).isIntegralHomologySphere_iff.1 hM
    rw [← hmap W hW] at hx
    exact Finsupp.mapDomain_injective injective_toClosedClass hx ▸
      lmapDomain_mem_yGraphBrackets h hM ⟨U, W, hW, hS, hU, hT, rfl⟩

end Published3.Links

end
