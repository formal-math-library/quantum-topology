/-
The manifold of the classes of flat connections from its representations.
-/
import Canon.Lemmas.ChernSimons.VariationFamilies
import Canon.Lemmas.Manifold.EuclideanFiniteProduct

/-!
# The manifold of classes from representations

Let the classes of the flat connections be told apart by the classes of finitely many
representations, each with values in a manifold of classes with smooth local sections, and let
smooth families of representations near those of a connection be realised by smooth families of
connections.  Then the classes of connections are an open subset of the product of the manifolds,
so a manifold, with smooth classes of smooth families and smooth local sections.

## Main definitions and results

* `ChernSimons.StarModuli.classOf`: the classes of the representations of a class.
* `ChernSimons.StarModuli.isOpen_range_classOf`: they fill an open set.
* `ChernSimons.StarModuli.exists_manifold_of_classes`: the manifold.
-/

open Bundle Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons.StarModuli

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} {D : UniversalData I G ξ lam}
  {P : SurfaceBundle I G}
  {C : Type} {R : C → Type} [∀ c, Group (R c)] {U : ∀ c, Set (R c →* G)}
  {M : C → Type} (p : ∀ c, U c → M c) (hol : flatStar D P → ∀ c, U c)
  (hclass : ∀ A A', StarModuli.mk D P A = StarModuli.mk D P A' ↔
    ∀ c, p c (hol A c) = p c (hol A' c))

/-- The classes of the representations of a class of connections. -/
def classOf : StarModuli D P → ∀ c, M c :=
  Quot.lift (fun A c => p c (hol A c)) fun A A' h =>
    funext ((hclass A A').1 (Quot.sound h))

/-- The classes of the representations of the class of a connection. -/
@[simp] theorem classOf_mk (A : flatStar D P) :
    classOf p hol hclass (StarModuli.mk D P A) = fun c => p c (hol A c) :=
  rfl

/-- The representations tell the classes apart. -/
theorem classOf_injective : Function.Injective (classOf p hol hclass) := by
  intro m m' h
  obtain ⟨A, rfl⟩ := Quot.exists_rep m
  obtain ⟨A', rfl⟩ := Quot.exists_rep m'
  exact (hclass A A').2 fun c => congrFun h c

variable [Fintype C] {d : C → ℕ} [∀ c, TopologicalSpace (M c)]
  [∀ c, ChartedSpace (EuclideanSpace ℝ (Fin (d c))) (M c)]
  (hsec : ∀ c (φ : U c), ∃ (W : Set (M c)) (κ : M c → EuclideanSpace ℝ (Fin (d c)))
    (s : EuclideanSpace ℝ (Fin (d c)) → U c), IsOpen W ∧ p c φ ∈ W ∧
      ContMDiffOn (𝓡 (d c)) (𝓡 (d c)) ∞ κ W ∧
      (∀ γ, ContMDiff (𝓡 (d c)) I ∞ fun z => (s z).1 γ) ∧ s (κ (p c φ)) = φ ∧
      ∀ x ∈ W, p c (s (κ x)) = x)
  (hreal : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (ρ : V → ∀ c, U c) (A₀ : flatStar D P) (v₀ : V),
    (∀ c γ, ContMDiff 𝓘(ℝ, V) I ∞ fun v => (ρ v c).1 γ) → ρ v₀ = hol A₀ →
    ∃ (N : Set V) (γ : V → flatStar D P), IsOpen N ∧ v₀ ∈ N ∧
      P.IsSmoothFamily (fun v => (γ v).1) ∧ ∀ v ∈ N, hol (γ v) = ρ v)

include hsec hreal in
/-- Around the classes of a connection the classes of the representations are those of a smooth
family of connections. -/
theorem exists_family_classOf (A₀ : flatStar D P) :
    ∃ (O : Set (∀ c, M c)) (κ : (∀ c, M c) → ∀ c, EuclideanSpace ℝ (Fin (d c)))
      (γ : (∀ c, EuclideanSpace ℝ (Fin (d c))) → flatStar D P),
      IsOpen O ∧ classOf p hol hclass (StarModuli.mk D P A₀) ∈ O ∧
      (∀ c, ∀ x ∈ O, ∃ W, IsOpen W ∧ x c ∈ W ∧ ∃ f, ContMDiffOn (𝓡 (d c)) (𝓡 (d c)) ∞ f W ∧
        ∀ y : ∀ c, M c, y c ∈ W → κ y c = f (y c)) ∧
      P.IsSmoothFamily (fun v => (γ v).1) ∧
      ∀ x ∈ O, classOf p hol hclass (StarModuli.mk D P (γ (κ x))) = x := by
  choose W κ s hWo hφW hκ hs hs₀ hps using fun c => hsec c (hol A₀ c)
  obtain ⟨N, γ, hNo, hvN, hγ, hγρ⟩ := hreal _
    (fun (v : ∀ c, EuclideanSpace ℝ (Fin (d c))) c => s c (v c)) A₀
    (fun c => κ c (p c (hol A₀ c)))
    (fun c g => (hs c g).comp (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun c => EuclideanSpace ℝ (Fin (d c))) c).contDiff.contMDiff)
    (funext hs₀)
  set K : (∀ c, M c) → ∀ c, EuclideanSpace ℝ (Fin (d c)) := fun x c => κ c (x c) with hK
  have hKc : ContinuousOn K {x | ∀ c, x c ∈ W c} := continuousOn_pi.2 fun c =>
    (hκ c).continuousOn.comp (continuous_apply c).continuousOn fun x hx => hx c
  have hopen : IsOpen {x : ∀ c, M c | ∀ c, x c ∈ W c} := by
    simpa [Set.pi, eq_comm] using isOpen_set_pi finite_univ fun c _ => hWo c
  refine ⟨{x | ∀ c, x c ∈ W c} ∩ K ⁻¹' N, K, γ, hKc.isOpen_inter_preimage hopen hNo,
    ⟨fun c => hφW c, hvN⟩, fun c x hx => ⟨W c, hWo c, hx.1 c, κ c, hκ c, fun _ _ => rfl⟩, hγ,
    fun x hx => ?_⟩
  funext c
  rw [classOf_mk, hγρ _ hx.2]
  exact hps c _ (hx.1 c)

include hsec hreal in
/-- The classes of the representations fill an open set of the product. -/
theorem isOpen_range_classOf : IsOpen (range (classOf p hol hclass)) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨m, rfl⟩
  obtain ⟨A₀, rfl⟩ := Quot.exists_rep m
  obtain ⟨O, κ, γ, hO, hA, -, -, hmk⟩ := exists_family_classOf p hol hclass hsec hreal A₀
  exact mem_of_superset (hO.mem_nhds hA) fun x hx => ⟨_, hmk x hx⟩

variable [∀ c, IsManifold (𝓡 (d c)) ∞ (M c)] [∀ c, T2Space (M c)]
  [∀ c, SecondCountableTopology (M c)]

include hsec hreal in
/-- **The manifold of classes**: classes of smooth families are smooth, and there are smooth
local sections. -/
theorem exists_manifold_of_classes
    (hp : ∀ c (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      (ρ : V → U c), (∀ γ, ContMDiff 𝓘(ℝ, V) I ∞ fun v => (ρ v).1 γ) →
        ContMDiff 𝓘(ℝ, V) (𝓡 (d c)) ∞ fun v => p c (ρ v))
    (hfam : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      (γ : V → flatStar D P), P.IsSmoothFamily (fun v => (γ v).1) →
        ∀ c g, ContMDiff 𝓘(ℝ, V) I ∞ fun v => (hol (γ v) c).1 g) :
    ∃ (_ : TopologicalSpace (StarModuli D P)) (_ : T2Space (StarModuli D P))
      (_ : SecondCountableTopology (StarModuli D P))
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin (∑ c, d c))) (StarModuli D P))
      (_ : IsManifold (𝓡 (∑ c, d c)) ∞ (StarModuli D P)),
      IsOpenEmbedding (classOf p hol hclass) ∧
      (∀ c, ContMDiff (𝓡 (∑ c, d c)) (𝓡 (d c)) ∞ fun m => classOf p hol hclass m c) ∧
      (∀ m, Function.Bijective fun (v : TangentSpace (𝓡 (∑ c, d c)) m) c =>
        mfderiv (𝓡 (∑ c, d c)) (𝓡 (d c)) (fun m => classOf p hol hclass m c) m v) ∧
      (∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
        (γ : V → flatStar D P), P.IsSmoothFamily (fun v => (γ v).1) →
          ContMDiff 𝓘(ℝ, V) (𝓡 (∑ c, d c)) ∞ fun v => StarModuli.mk D P (γ v)) ∧
      ∀ m, ∃ (O : Set (StarModuli D P)) (s : StarModuli D P → flatStar D P), IsOpen O ∧
        m ∈ O ∧ (∀ x ∈ O, StarModuli.mk D P (s x) = x) ∧
        ContMDiffOn ((𝓡 (∑ c, d c)).prod P.IQ.tangent) 𝓘(ℝ, E) ∞
          (fun z : StarModuli D P × TangentBundle P.IQ P.bundle.E =>
            @id E ((s z.1).1.1 z.2.1 z.2.2)) (O ×ˢ univ) := by
  set g := classOf p hol hclass
  have hg : @IsOpenEmbedding _ _ (TopologicalSpace.induced g inferInstance) _ g :=
    letI := TopologicalSpace.induced g inferInstance
    ⟨⟨⟨rfl⟩, classOf_injective p hol hclass⟩, isOpen_range_classOf p hol hclass hsec hreal⟩
  let tY : TopologicalSpace (StarModuli D P) := TopologicalSpace.induced g inferInstance
  obtain ⟨L⟩ := Manifold.FiniteProduct.nonempty_equiv d
  let cY := Manifold.FiniteProduct.chartedSpace L hg
  refine ⟨tY, hg.isEmbedding.t2Space, hg.isInducing.secondCountableTopology, cY,
    Manifold.FiniteProduct.isManifold L hg, hg,
    fun c => Manifold.FiniteProduct.contMDiff_apply L hg c,
    fun m => Manifold.FiniteProduct.bijective_mfderiv L hg m, ?_, ?_⟩
  · intro V _ _ _ γ hγ
    exact (Manifold.FiniteProduct.contMDiff_iff L hg).2 fun c =>
      hp c V (fun v => hol (γ v) c) fun a => hfam V γ hγ c a
  · intro m
    obtain ⟨A₀, rfl⟩ := Quot.exists_rep m
    obtain ⟨O, κ, γ, hO, hA, hκ, hγ, hmk⟩ := exists_family_classOf p hol hclass hsec hreal A₀
    refine ⟨g ⁻¹' O, fun x => γ (κ (g x)), hg.continuous.isOpen_preimage O hO, hA,
      fun x hx => classOf_injective p hol hclass (hmk _ hx), ?_⟩
    refine hγ.comp_contMDiffOn (f := fun z : StarModuli D P × TangentBundle P.IQ P.bundle.E =>
      (κ (g z.1), z.2)) ?_
    refine ContMDiffOn.prodMk ?_ contMDiffOn_snd
    refine ContMDiffOn.comp (g := fun x => κ (g x)) (t := g ⁻¹' O) ?_ contMDiffOn_fst
      fun z hz => hz.1
    refine fun x hx => ContMDiffAt.contMDiffWithinAt ?_
    refine contMDiffAt_pi_space.2 fun c => ?_
    obtain ⟨W, hW, hxW, f, hf, hfκ⟩ := hκ c (g x) hx
    have hc := Manifold.FiniteProduct.contMDiff_apply (k := ∞) L hg c
    refine ((hf.contMDiffAt (hW.mem_nhds hxW)).comp x hc.contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [hc.continuous.continuousAt.preimage_mem_nhds (hW.mem_nhds hxW)] with y hy
    exact hfκ (g y) hy

end ChernSimons.StarModuli

end
