/-
The generators of a Spin^c structure on stages and their behaviour at bends.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Flavours.Proofs.SpinStabilisation
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MOV.Proofs.SideDiagrams
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.GeneratorClass
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.Proofs.BendClass
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.Proofs.CompatibleFieldExists
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.Proofs.FrameExists

/-!
# Generators of a Spin^c structure at a bend

A generator of a stage is in the set of a class when a numbering of its points has this class for
the two closed sides, the circles and the basepoint of the stage.  On a stage at a side each
generator is in exactly one of these sets.  The generators of a stage stabilised at a bend are
those of the stage with the crossing of the two ovals added, and these have the same classes
(Ozsváth and Szabó, Section 10).

## Main definitions

* `FloerAnalysis.MOV.Stage.spinSet A s`: the generators of `A` with the class `s`.

## Main results

* `FloerAnalysis.MOV.Stage.existsUnique_mem_spinSet`: each generator has one class.
* `FloerAnalysis.MOV.Stage.IsBendStep.exists_isStabilisedSet_spinSet`: bends keep the classes.
-/

open scoped Manifold ContDiff
open Set Function HeegaardFloer HeegaardFloer.IsGeneratorSpinClass SymmetricProductSpace Canon

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.MOV.Stage

open _root_.FloerAnalysis _root_.FloerAnalysis.MOV _root_.FloerAnalysis.MOV.Stage
open FurtherProofs.RationalSurgery

variable {M : Canon.ClosedOrientedManifold 3} {A B : Stage M}
  {s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier}

/-- The generators of the stage whose points, in some numbering, have the class `s`. -/
def spinSet (A : Stage M) (s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier) :
    Set A.diagram.Generator :=
  {x | ∃ p : Fin A.diagram.d → A.diagram.Surface, SymmetricProductSpace.mk p = x.1 ∧
    IsGeneratorSpinClass (closure A.side) A.sideᶜ (fun i => A.map ∘ A.diagram.lower i)
      (fun i => A.map ∘ A.diagram.upper i) (A.map (A.diagram.w (Fin.cast A.k_eq_one.symm 0)))
      (A.map ∘ p) s}

/-- A numbering of a generator has one point on each lower and on each upper circle. -/
theorem exists_perms_of_mk_eq {x : A.diagram.Generator}
    {p : Fin A.diagram.d → A.diagram.Surface} (hp : SymmetricProductSpace.mk p = x.1) :
    ∃ σ τ : Equiv.Perm (Fin A.diagram.d), (∀ k, p k ∈ range (A.diagram.lower (σ k))) ∧
      ∀ k, p k ∈ range (A.diagram.upper (τ k)) := by
  obtain ⟨⟨a, ha, hax⟩, b, hb, hbx⟩ := x.2
  obtain ⟨σ, rfl⟩ := (mk_eq_mk_iff a p).1 (hax.trans hp.symm)
  obtain ⟨τ, hτ⟩ := (mk_eq_mk_iff b (a ∘ σ)).1 (hbx.trans hp.symm)
  exact ⟨σ, τ, fun k => ha (σ k), fun k => congrFun hτ k ▸ hb (τ k)⟩

/-- The surface of a stage is the level between its closed sides. -/
theorem map_mem_level (A : Stage M) (q : A.diagram.Surface) :
    A.map q ∈ closure A.side ∩ A.sideᶜ := by
  have h := A.placed.range_eq.le (mem_range_self q)
  rwa [A.isOpen_side.frontier_eq] at h

/-- The basepoint is off the circles. -/
theorem map_basepoint_notMem (A : Stage M) (i : Fin A.diagram.d) (m : Fin A.diagram.k) :
    A.map (A.diagram.w m) ∉ range (A.map ∘ A.diagram.lower i) ∧
      A.map (A.diagram.w m) ∉ range (A.map ∘ A.diagram.upper i) := by
  constructor <;> rintro ⟨u, hu⟩ <;> have h := A.placed.isEmbedding.injective hu
  exacts [A.diagram.w_notMem m (Or.inl (mem_iUnion.2 ⟨i, u, h⟩)),
    A.diagram.w_notMem m (Or.inr (mem_iUnion.2 ⟨i, u, h⟩))]

/-- The circles of a stage are continuous in the manifold. -/
theorem continuous_map_comp (A : Stage M) {γ : Circle → A.diagram.Surface}
    (h : _root_.Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ) : Continuous (A.map ∘ γ) :=
  A.placed.isEmbedding.continuous.comp h.contMDiff.continuous

/-- A complex diagram with one basepoint has a compatible field, whatever the indices. -/
private theorem exists_isCompatibleField_cast {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {o : _root_.Manifold.Orientation (𝓡 3) M.carrier} {g k d : ℕ} (hk : k = 1)
    (hd : g + k - 1 = d) {H₁ H₂ : Set M.carrier} {lo up : Fin d → Circle → S}
    {z : Fin k → M.carrier} {emb : S → M.carrier}
    (h : IsComplexHeegaardDiagram o g k H₁ H₂ (fun i => emb ∘ lo (Fin.cast hd i))
      (fun i => emb ∘ up (Fin.cast hd i)) z emb) :
    ∃ w, IsCompatibleField H₁ H₂ (fun i => emb ∘ lo i) (fun i => emb ∘ up i) w := by
  subst hk hd
  exact SpinClass.exists_isCompatibleField_of_isComplexHeegaardDiagram h

/-- **Each generator of a stage at a side has exactly one class.** -/
theorem existsUnique_mem_spinSet [ConnectedSpace M.carrier] (hA : IsSide A.side)
    (x : A.diagram.Generator) : ∃! s, x ∈ A.spinSet s := by
  obtain ⟨w, hw⟩ := exists_isCompatibleField_cast A.k_eq_one A.diagram.genus_add_k_sub_one
    (A.isComplexHeegaardDiagram hA)
  obtain ⟨fr, hfr⟩ := SpinClass.exists_isLocalFrameOn
    (_root_.Manifold.Orientation.ofOther M.orientation)
  obtain ⟨p, hp⟩ := mk_surjective x.1
  obtain ⟨σ, τ, hσ, hτ⟩ := exists_perms_of_mk_eq hp
  set m := Fin.cast A.k_eq_one.symm 0
  have hH : closure A.side ∪ A.sideᶜ = univ :=
    eq_univ_of_subset (union_subset_union_left _ subset_closure) (union_compl_self A.side)
  have hxα : ∀ k, (A.map ∘ p) k ∈ range (A.map ∘ A.diagram.lower (σ k)) := fun k => by
    rw [range_comp]
    exact mem_image_of_mem _ (hσ k)
  have hxβ : ∀ k, (A.map ∘ p) k ∈ range (A.map ∘ A.diagram.upper (τ k)) := fun k => by
    rw [range_comp]
    exact mem_image_of_mem _ (hτ k)
  obtain ⟨v, hv, hball⟩ := SpinClass.exists_isBallChange hw hH σ τ hxα hxβ
    (A.map_mem_level (A.diagram.w m)) (fun i => (A.map_basepoint_notMem i m).1)
    fun i => (A.map_basepoint_notMem i m).2
  refine ⟨_, ⟨p, hp, SpinBalls.isGeneratorSpinClass_iff.2 ⟨w, hw, v, hv, hball, rfl⟩⟩, ?_⟩
  rintro t ⟨p', hp', ht⟩
  obtain ⟨π, rfl⟩ := (mk_eq_mk_iff p p').1 (hp.trans hp'.symm)
  have ht' := SpinClass.isGeneratorSpinClass_comp_perm π.symm ht
  rw [show (A.map ∘ (p ∘ π)) ∘ π.symm = A.map ∘ p from funext fun k => by simp] at ht'
  exact SpinClass.isGeneratorSpinClass_unique hfr hH
    (fun i => A.continuous_map_comp (A.diagram.lower_isSmoothEmbedding i))
    (fun i => A.continuous_map_comp (A.diagram.upper_isSmoothEmbedding i)) σ τ hxα hxβ
    (A.map_mem_level (A.diagram.w m)) (fun i => (A.map_basepoint_notMem i m).1)
    (fun i => (A.map_basepoint_notMem i m).2) ht'
    (SpinBalls.isGeneratorSpinClass_iff.2 ⟨w, hw, v, hv, hball, rfl⟩)

/-- A family of sets which is another with one set added is numbered accordingly. -/
private theorem exists_equiv_option {X : Type*} {d d' : ℕ} {γ : Fin d → Set X}
    {δ : Fin d' → Set X} {o : Set X} (hδ : Injective δ) (hγ : Injective γ) (ho : o ∉ range γ)
    (h : range δ = insert o (range γ)) :
    ∃ e : Fin d' ≃ Option (Fin d), ∀ k, δ k = (e k).elim o γ := by
  have hinj : Injective fun i : Option (Fin d) => i.elim o γ := by
    rintro (_ | i) (_ | j) hij
    exacts [rfl, absurd ⟨j, hij.symm⟩ ho, absurd ⟨i, hij⟩ ho, congrArg some (hγ hij)]
  have hr : range δ = range fun i : Option (Fin d) => i.elim o γ :=
    h.trans (by ext; simp [Option.exists, eq_comm])
  refine ⟨(Equiv.ofInjective δ hδ).trans
    ((Equiv.setCongr hr).trans (Equiv.ofInjective _ hinj).symm), fun k => ?_⟩
  exact (Equiv.apply_ofInjective_symm hinj ⟨δ k, hr ▸ mem_range_self k⟩).symm

/-- The circles of the stabilised stage in the manifold: one is the oval, the others are those
of the stage. -/
private theorem exists_equiv_circles {ψ : OpenPartialHomeomorph M.carrier BirthModel.Space}
    {f : OpenPartialHomeomorph A.diagram.Surface B.diagram.Surface}
    {c : Fin A.diagram.d → Circle → A.diagram.Surface}
    {c' : Fin B.diagram.d → Circle → B.diagram.Surface} {o : Set M.carrier}
    (ho : o.Nonempty) (hoψ : o ⊆ ψ.source)
    (hc : ∀ i, Disjoint ψ.source (range (A.map ∘ c i)))
    (hcd : Pairwise fun i j => Disjoint (range (c i)) (range (c j)))
    (hcd' : Pairwise fun i j => Disjoint (range (c' i)) (range (c' j)))
    (hfix : ∀ x, (A.map x ∈ ψ.source → 71 ≤ ‖ψ (A.map x)‖) → x ∈ f.source ∧ B.map (f x) = A.map x)
    {a a' : Fin B.diagram.d}
    (hr : range (range ∘ c') = insert (range (c' a)) (range fun i => range (f ∘ c i)))
    (ha' : range (B.map ∘ c' a') = o) :
    ∃ e : Fin B.diagram.d ≃ Option (Fin A.diagram.d),
      ∀ k, range (B.map ∘ c' k) = (e k).elim o fun i => range (A.map ∘ c i) := by
  have hBc : ∀ i, range (B.map ∘ (f ∘ c i)) = range (A.map ∘ c i) := fun i =>
    congrArg range (funext fun u => (hfix _ fun hs =>
      absurd ⟨u, rfl⟩ (disjoint_left.1 (hc i) hs)).2)
  have hne : ∀ i, o ≠ range (A.map ∘ c i) := fun i e => by
    obtain ⟨q, hq⟩ := ho
    exact disjoint_left.1 (hc i) (hoψ hq) (e ▸ hq)
  -- the oval is the new circle
  have haa : range (c' a') = range (c' a) := by
    rcases hr.le ⟨a', rfl⟩ with h | ⟨i, hi⟩
    · exact h
    · have hi' : range (f ∘ c i) = range (c' a') := hi
      exact absurd (by rw [← hBc i, range_comp B.map (f ∘ c i), hi', ← range_comp, ha']) (hne i)
  refine exists_equiv_option (γ := fun i => range (A.map ∘ c i))
    (δ := fun k => range (B.map ∘ c' k)) ?_ ?_ ?_ ?_
  · intro k l h
    simp only [range_comp B.map] at h
    exact FloerAnalysis.Transport.injective_range_of_disjoint hcd'
      (B.placed.isEmbedding.injective.image_injective h)
  · intro k l h
    simp only [range_comp A.map] at h
    exact FloerAnalysis.Transport.injective_range_of_disjoint hcd
      (A.placed.isEmbedding.injective.image_injective h)
  · rintro ⟨i, hi⟩
    exact hne i hi.symm
  · rw [← haa] at hr
    have h := congrArg (image (image B.map)) hr
    rw [← range_comp, image_insert_eq, ← range_comp] at h
    have hi : range (fun i => range (A.map ∘ c i)) =
        range fun i => range (B.map ∘ (f ∘ c i)) := congrArg range (funext fun i => (hBc i).symm)
    rw [hi, ← ha']
    simpa only [comp_def, ← range_comp] using h

/-- The ovals lie in the ball of radius `8`. -/
private theorem image_ovalLoop_subset {ψ : OpenPartialHomeomorph M.carrier BirthModel.Space}
    (hball : Metric.closedBall (0 : BirthModel.Space) 128 ⊆ ψ.target) {σ : ℝ} (hσ : σ ^ 2 = 1)
    (i : Fin 3) : range (BendLevel.ovalLoop σ i) ⊆ ψ.target := by
  rintro - ⟨u, rfl⟩
  exact hball (mem_closedBall_zero_iff.2
    ((BirthModel.norm_ovalDisc_le hσ i (u : ℂ)).trans (by norm_num)))

/-- **Over a generator of a stage the generator at the bend has the same class.** -/
private theorem mem_spinSet_of_over [ConnectedSpace M.carrier]
    {ψ : OpenPartialHomeomorph M.carrier BirthModel.Space} {q : A.diagram.Surface}
    {f : OpenPartialHomeomorph A.diagram.Surface B.diagram.Surface}
    (hψ : IsBendChart ∅ A.side B.side ψ)
    (hl : ∀ i, Disjoint ψ.source (range (A.map ∘ A.diagram.lower i)))
    (hu : ∀ j, Disjoint ψ.source (range (A.map ∘ A.diagram.upper j)))
    (hw : Disjoint ψ.source (range (A.map ∘ A.diagram.w)))
    (hmap : A.diagram.IsStabilisationMap B.diagram q f)
    (hBw : range B.diagram.w = f '' range A.diagram.w)
    (hfix : ∀ x, (A.map x ∈ ψ.source → 71 ≤ ‖ψ (A.map x)‖) → x ∈ f.source ∧ B.map (f x) = A.map x)
    {a b : Fin B.diagram.d}
    (ha : range (B.map ∘ B.diagram.lower a) = ψ.symm '' range (BendLevel.ovalLoop 1 1))
    (hb : range (B.map ∘ B.diagram.upper b) = ψ.symm '' range (BendLevel.ovalLoop (-1) 2))
    {x : A.diagram.Generator} {y : B.diagram.Generator}
    (hxy : ∀ u ∈ points x.1, f u ∈ points y.1) (hx : x ∈ A.spinSet s) : y ∈ B.spinSet s := by
  obtain ⟨p, hpx, hp⟩ := hx
  obtain ⟨σ, τ, hσ, hτ⟩ := exists_perms_of_mk_eq hpx
  obtain ⟨hψa, hball, hin, hout, -⟩ := hψ
  obtain ⟨a₁, b₁, -, -, -, -, -, -, -, -, hlo, hup⟩ := hmap
  obtain ⟨fr, hfr⟩ := SpinClass.exists_isLocalFrameOn
    (_root_.Manifold.Orientation.ofOther M.orientation)
  have h1 := image_ovalLoop_subset hball (one_pow 2) 1
  have h2 := image_ovalLoop_subset hball (show (-1 : ℝ) ^ 2 = 1 by norm_num) 2
  have hoψ : ∀ {o : Set BirthModel.Space}, o ⊆ ψ.target → ψ.symm '' o ⊆ ψ.source := fun ho =>
    image_subset_iff.2 fun u hu => ψ.map_target (ho hu)
  obtain ⟨e, he⟩ := exists_equiv_circles ((range_nonempty _).image _) (hoψ h1) hl
    A.diagram.lower_disjoint B.diagram.lower_disjoint hfix hlo ha
  obtain ⟨e', he'⟩ := exists_equiv_circles ((range_nonempty _).image _) (hoψ h2) hu
    A.diagram.upper_disjoint B.diagram.upper_disjoint hfix hup hb
  obtain ⟨r, hr, hry⟩ := y.2.1
  obtain ⟨σ', τ', hσ', hτ'⟩ := exists_perms_of_mk_eq hry
  have hBlow : ∀ k, B.map (r k) ∈ (e k).elim (ψ.symm '' range (BendLevel.ovalLoop 1 1))
      fun i => range (A.map ∘ A.diagram.lower i) := fun k => by
    rw [← he k, range_comp]
    exact mem_image_of_mem _ (hr k)
  -- the points of the generator at the bend
  have hpts : ∀ k, B.map (r k) = (e k).elim (ψ.symm 0) fun i => A.map (p (σ.symm i)) := by
    intro k
    cases hek : e k with
    | none =>
      have hk1 : B.map (r k) ∈ ψ.symm '' range (BendLevel.ovalLoop 1 1) := by
        simpa [hek] using hBlow k
      have hk2 : B.map (r k) ∈ range (B.map ∘ B.diagram.upper (τ' k)) := by
        rw [range_comp]
        exact mem_image_of_mem _ (hτ' k)
      rw [he' (τ' k)] at hk2
      cases hek' : e' (τ' k) with
      | none =>
        simp only [hek', Option.elim_none] at hk2
        obtain ⟨u, hu1, hu'⟩ := hk1
        obtain ⟨v, hv2, hv'⟩ := hk2
        obtain rfl : v = u := ψ.symm.injOn (h2 hv2) (h1 hu1) (hv'.trans hu'.symm)
        have hv0 : v = 0 := BendLevel.inter_ovalLoop.le ⟨hu1, hv2⟩
        rw [← hv', hv0, Option.elim_none]
      | some j =>
        simp only [hek', Option.elim_some] at hk2
        exact absurd hk2 (disjoint_left.1 (hu j) (hoψ h1 hk1))
    | some i =>
      -- the point of the generator on that circle is carried to it
      have hp' : A.map (p (σ.symm i)) ∈ range (A.map ∘ A.diagram.lower i) := by
        rw [range_comp]
        simpa using mem_image_of_mem A.map (hσ (σ.symm i))
      have hout' : A.map (p (σ.symm i)) ∉ ψ.source := fun hs => disjoint_left.1 (hl i) hs hp'
      obtain ⟨k', hk'⟩ := mem_points_mk.1
        (hry.symm ▸ hxy _ (hpx ▸ mem_points_mk.2 ⟨σ.symm i, rfl⟩) :
          f (p (σ.symm i)) ∈ points (SymmetricProductSpace.mk r))
      have hk'' : B.map (r k') = A.map (p (σ.symm i)) := by
        rw [hk', (hfix _ fun hs => absurd hs hout').2]
      obtain rfl : k' = k := by
        by_contra hne
        have hmem : B.map (r k') ∈ range (B.map ∘ B.diagram.lower k) := by
          rw [he k, hek, hk'']
          exact hp'
        rw [range_comp] at hmem
        exact disjoint_left.1 (B.diagram.lower_disjoint hne) (hr k')
          ((B.placed.isEmbedding.injective.mem_set_image).1 hmem)
      simpa using hk''
  have hz : ∀ m m', B.map (B.diagram.w m) = A.map (A.diagram.w m') := fun m m' => by
    obtain ⟨-, ⟨m₀, rfl⟩, hm⟩ := hBw.le (mem_range_self m)
    have : Subsingleton (Fin A.diagram.k) := by rw [A.k_eq_one]; infer_instance
    rw [← hm, (hfix _ fun hs => absurd ⟨m₀, rfl⟩ (disjoint_left.1 hw hs)).2,
      Subsingleton.elim m₀ m']
  refine ⟨r, hry, ?_⟩
  rw [hz _ (Fin.cast A.k_eq_one.symm 0),
    show B.map ∘ r = fun k => ((e.trans (Equiv.optionCongr σ.symm)) k).elim (ψ.symm 0) (A.map ∘ p)
      from funext fun k => by rw [comp_apply, hpts k]; cases h : e k <;>
        simp only [Equiv.trans_apply, h, Equiv.optionCongr_apply, Option.map_none, Option.map_some,
          Option.elim_none, Option.elim_some, comp_apply]]
  refine SpinClass.isGeneratorSpinClass_bend hfr hψa hball hin hout
    (fun i => A.continuous_map_comp (A.diagram.lower_isSmoothEmbedding i))
    (fun i => A.continuous_map_comp (A.diagram.upper_isSmoothEmbedding i)) hl hu
    (A.map_mem_level _) (fun hs => disjoint_left.1 hw hs ⟨_, rfl⟩)
    (fun i => (A.map_basepoint_notMem i _).1) (fun i => (A.map_basepoint_notMem i _).2) σ τ
    (fun k => ?_) (fun k => ?_) e e' (e.trans (Equiv.optionCongr σ.symm)) he he' hp
  · rw [range_comp]
    exact mem_image_of_mem _ (hσ k)
  · rw [range_comp]
    exact mem_image_of_mem _ (hτ k)

/-- **Bends keep the classes.**  For a stage stabilised at a bend the connected sum map relates
the sets of each class. -/
theorem IsBendStep.exists_isStabilisedSet_spinSet [ConnectedSpace M.carrier]
    (h : IsBendStep A B) (hA : IsSide A.side) :
    ∃ (q : A.diagram.Surface) (f : OpenPartialHomeomorph A.diagram.Surface B.diagram.Surface),
      A.diagram.IsStabilisationMap B.diagram q f ∧
        range B.diagram.w = f '' range A.diagram.w ∧
        (∃ m, q ∈ connectedComponentIn
          (⋃ j, range (A.diagram.lower j) ∪ range (A.diagram.upper j))ᶜ (A.diagram.w m)) ∧
        ∀ s, FlavourLevels.IsStabilisedSet f (A.spinSet s) (B.spinSet s) := by
  obtain ⟨ψ, q, f, hψ, -, hl, hu, hw, hreg, -, hmap, hBw, hfix, a, b, ha, hb⟩ := id h
  refine ⟨q, f, hmap, hBw, hreg, fun s x y hxy => ⟨fun hx => ?_, fun hy => ?_⟩⟩
  · exact mem_spinSet_of_over hψ hl hu hw hmap hBw hfix ha hb hxy hx
  · obtain ⟨t, ht, -⟩ := existsUnique_mem_spinSet hA x
    obtain rfl : t = s := (existsUnique_mem_spinSet (h.isSide hA) y).unique
      (mem_spinSet_of_over hψ hl hu hw hmap hBw hfix ha hb hxy ht) hy
    exact ht

end FurtherProofs.RationalSurgery.FloerAnalysis.MOV.Stage
