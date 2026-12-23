/-
Lasagna algebras of colourings with weights.
-/
import Canon.Lemmas.Lasagna.KoszulSign
import Canon.Lemmas.Lasagna.ShiftedTheory
import Canon.Lemmas.Lasagna.WeightedColouring.Parts

/-!
# Lasagna algebras of weighted colourings

Fix finitely many colours with invertible weights.  A colouring of a surface has the product of the
powers `η_c ^ χ` of the weights as its weight, where `χ` is the Euler characteristic of the part of
colour `c`.  The sums over the colourings of lasagna surfaces with these weights are the
two-dimensional field theory of a semisimple Frobenius algebra.  If a permutation of the colours
multiplies all weights by `q ^ (1 - N)`, then the functions of colourings that it multiplies by
`q ^ j` form the part of quantum degree `j` of a lasagna algebra for `N`.

## Main definitions

* `Lasagna.ColourWeights C R N`: weights of colours with such a permutation.
* `Lasagna.ColourWeights.weightedSum`: the sum over the colourings of a surface.
* `Lasagna.ColourWeights.theory`: the lasagna algebra.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set AlgebraicTopology
open FloerLinks.ColouringTheory (out inp extensions mem_extensions compactSpace_carrier)

noncomputable section

namespace Lasagna

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere of `ℝ⁴`. -/
private abbrev S3 : Set E4 := sphere 0 1

/-- **Weights of colours** with a grading for `N`: a permutation of the colours that multiplies all
weights by the power `1 - N` of a unit. -/
structure ColourWeights (C R : Type) [CommRing R] (N : ℕ) where
  /-- The weight of a disc of a colour. -/
  weight : C → Rˣ
  /-- The permutation of the colours. -/
  turn : Equiv.Perm C
  /-- The unit by which it acts in quantum degree `1`. -/
  root : Rˣ
  /-- A disc has quantum degree `1 - N`. -/
  weight_turn : ∀ c, weight (turn c) = root ^ (1 - (N : ℤ)) * weight c

namespace ColourWeights

variable {C R : Type} [Fintype C] [CommRing R] {N : ℕ} (w : ColourWeights C R N)
  {ι ι' : Type} {L : ι → SphereLink} {T : SphereLink}

/-- The weight of a colouring. -/
def total {X : Type} [TopologicalSpace X] (f : LocallyConstant X C) : Rˣ :=
  ∏ c, w.weight c ^ eulerCharacteristic (f ⁻¹' {c})

/-- Homeomorphisms keep the weight. -/
theorem total_comap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    (f : LocallyConstant Y C) : w.total (f.comap ⟨e, e.continuous⟩) = w.total f :=
  Finset.prod_congr rfl fun c _ => congrArg (w.weight c ^ ·)
    (eulerCharacteristic_eq_of_homeomorph (e.subtype fun _ => Iff.rfl))

/-- A colouring whose parts have Euler characteristic `0` has weight `1`. -/
theorem total_eq_one {X : Type} [TopologicalSpace X] {f : LocallyConstant X C}
    (h : ∀ c, eulerCharacteristic (f ⁻¹' {c}) = 0) : w.total f = 1 :=
  Finset.prod_eq_one fun c _ => by rw [h, zpow_zero]

omit [CommRing R] in
/-- The Euler characteristic of a surface is the sum of those of its coloured parts. -/
theorem sum_eulerCharacteristic (S : Surface (𝓡 4) E4) (f : LocallyConstant S.carrier C) :
    ∑ c, eulerCharacteristic (f ⁻¹' {c}) = eulerCharacteristic S.carrier := by
  obtain ⟨X, _, _, _, _, _, -, i, -, hi, hinj, -, -, -, -, hcar, -⟩ := S.exists_parametrization'
  let e : X ≃ₜ S.carrier :=
    (hi.continuous.isClosedEmbedding hinj).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr hcar.symm)
  let _ : ChartedSpace (EuclideanHalfSpace 2) S.carrier := e.chartedSpace
  have := e.compactSpace
  exact (exists_isHomologyFinite_sum_of_partition (fun c => f ⁻¹' {c})
    (fun c => f.isLocallyConstant _)
    (fun c c' h => disjoint_left.2 fun x hx hx' => h (hx.symm.trans hx'))
    (eq_univ_of_forall fun x => mem_iUnion.2 ⟨f x, rfl⟩)
    fun c => exists_isHomologyFinite_of_isClopen (𝓡∂ 2)
      (f.isLocallyConstant.isClopen_fiber c)).2.symm

/-- The permutation multiplies the weight by the unit of the degree of the surface. -/
theorem total_map_turn (S : Surface (𝓡 4) E4) (f : LocallyConstant S.carrier C) :
    w.total (f.map w.turn) =
      w.root ^ ((1 - (N : ℤ)) * eulerCharacteristic S.carrier) * w.total f := by
  have hpow : w.root ^ ((1 - (N : ℤ)) * eulerCharacteristic S.carrier) =
      ∏ c, w.root ^ ((1 - (N : ℤ)) * eulerCharacteristic (f ⁻¹' {c})) := by
    rw [← sum_eulerCharacteristic S f, Finset.mul_sum]
    exact map_prod (zpowersHom Rˣ w.root) (fun c => Multiplicative.ofAdd
      ((1 - (N : ℤ)) * eulerCharacteristic (f ⁻¹' {c}))) Finset.univ
  rw [hpow, total, total, ← Finset.prod_mul_distrib]
  refine (Equiv.prod_comp w.turn fun c => w.weight c ^ eulerCharacteristic
    ((f.map w.turn) ⁻¹' {c})).symm.trans (Finset.prod_congr rfl fun c _ => ?_)
  rw [w.weight_turn, mul_zpow, ← zpow_mul]
  have e : (f.map w.turn) ⁻¹' {w.turn c} = f ⁻¹' {c} := by
    ext x
    simp
  rw [e]

/-- The part of a bidegree of the functions on the colourings of a link: in homological degree `0`
those that the permutation of the colours multiplies by the power of its unit, and zero in the other
degrees. -/
def part (K : SphereLink) (p : ℤ × ℤ) : Submodule R (LocallyConstant K.carrier C → R) where
  carrier := {u | (p.1 ≠ 0 → u = 0) ∧ ∀ c, u (c.map w.turn) = (w.root ^ p.2 : Rˣ) * u c}
  zero_mem' := ⟨fun _ => rfl, fun c => (mul_zero _).symm⟩
  add_mem' := fun {u v} hu hv => ⟨fun hp => by rw [hu.1 hp, hv.1 hp, add_zero], fun c => by
    rw [Pi.add_apply, hu.2, hv.2, ← mul_add, Pi.add_apply]⟩
  smul_mem' := fun r u hu => ⟨fun hp => by rw [hu.1 hp, smul_zero], fun c => by
    rw [Pi.smul_apply, hu.2, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]⟩

variable [Fintype ι] (D : Diagram L T)

/-- **The weighted sum over the colourings of a surface** that extend a colouring of the output
link, of the products of the values of functions on the colourings of the input links. -/
def weightedSum (u : ∀ i, LocallyConstant (L i).carrier C → R) (c : LocallyConstant T.carrier C) :
    R :=
  ∑ f ∈ extensions D c, (w.total f : R) * ∏ i, u i (inp D i f)

/-- The weighted sum of functions in given bidegrees lies in the bidegree of the diagram. -/
theorem weightedSum_mem_part {d : ι → ℤ × ℤ} {u : ∀ i, LocallyConstant (L i).carrier C → R}
    (hu : ∀ i, u i ∈ w.part (L i) (d i)) :
    w.weightedSum D u ∈ w.part T (D.surface.degree N d) := by
  refine ⟨fun hp => ?_, fun c => ?_⟩
  · have hp' : ∑ i, (d i).1 ≠ 0 := by simpa [Surface.degree, Prod.fst_sum] using hp
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp'
    exact funext fun c => Finset.sum_eq_zero fun f _ => by
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [(hu i).1 hi, Pi.zero_apply]), mul_zero]
  · have hdeg : (w.root ^ (D.surface.degree N d).2 : Rˣ) =
        w.root ^ ((1 - (N : ℤ)) * eulerCharacteristic D.surface.carrier) *
          ∏ i, w.root ^ (d i).2 := by
      have h := map_prod (zpowersHom Rˣ w.root) (fun i => Multiplicative.ofAdd (d i).2) Finset.univ
      have h' : w.root ^ (∑ i, (d i).2) = ∏ i, w.root ^ (d i).2 := h
      rw [Surface.degree, Prod.snd_add, Prod.snd_sum, add_comm, zpow_add, h']
    rw [hdeg, weightedSum, weightedSum, Finset.mul_sum]
    refine (Finset.sum_bij (fun f _ => f.map w.turn) (fun f hf => ?_) (fun f _ g _ h => ?_)
      (fun f hf => ⟨f.map w.turn.symm, ?_, ?_⟩) fun f _ => ?_).symm
    · exact (mem_extensions D).2 (congrArg (LocallyConstant.map w.turn) ((mem_extensions D).1 hf))
    · exact LocallyConstant.ext fun x => w.turn.injective (LocallyConstant.congr_fun h x)
    · refine (mem_extensions D).2 ((congrArg (LocallyConstant.map w.turn.symm)
        ((mem_extensions D).1 hf)).trans (LocallyConstant.ext fun x => ?_))
      exact w.turn.symm_apply_apply _
    · exact LocallyConstant.ext fun x => w.turn.apply_symm_apply _
    · have hi : ∀ i, u i (inp D i (f.map w.turn)) = (w.root ^ (d i).2 : Rˣ) * u i (inp D i f) :=
        fun i => (hu i).2 (inp D i f)
      rw [w.total_map_turn, Finset.prod_congr rfl fun i _ => hi i, Finset.prod_mul_distrib]
      push_cast
      ring

/-- The map of a diagram: the weighted sums over the colourings of its surface. -/
def evaluation (d : ι → ℤ × ℤ) :
    MultilinearMap R (fun i => w.part (L i) (d i)) (w.part T (D.surface.degree N d)) :=
  (MultilinearMap.pi fun c => ∑ f ∈ extensions D c, (w.total f : R) •
    (MultilinearMap.mkPiAlgebra R ι R).compLinearMap fun i =>
      (LinearMap.proj (inp D i f)).comp (w.part (L i) (d i)).subtype).codRestrict
    (w.part T (D.surface.degree N d)) fun v => by
      convert w.weightedSum_mem_part D fun i => (v i).2
      funext c
      simp [weightedSum]

/-- The values of the map. -/
theorem coe_evaluation (d : ι → ℤ × ℤ) (v : ∀ i, w.part (L i) (d i)) :
    (w.evaluation D d v : LocallyConstant T.carrier C → R) = w.weightedSum D fun i => v i := by
  funext c
  simp [evaluation, weightedSum]

/-! ### The laws -/

/-- **Surfaces homeomorphic along the links have the same sums.** -/
theorem weightedSum_congr [Fintype ι'] {L' : ι' → SphereLink} {T' : SphereLink}
    (D' : Diagram L' T') (H : D.surface.carrier ≃ₜ D'.surface.carrier) (e : ι ≃ ι')
    (g : ∀ i, LocallyConstant (L' (e i)).carrier C → LocallyConstant (L i).carrier C)
    (hg : ∀ i f, inp D i (f.comap ⟨H, H.continuous⟩) = g i (inp D' (e i) f))
    (g₀ : LocallyConstant T'.carrier C ≃ LocallyConstant T.carrier C)
    (hg₀ : ∀ f, out D (f.comap ⟨H, H.continuous⟩) = g₀ (out D' f))
    {u : ∀ i, LocallyConstant (L i).carrier C → R} {u' : ∀ i, LocallyConstant (L' i).carrier C → R}
    (hu : ∀ i c, u' (e i) c = u i (g i c)) (c : LocallyConstant T'.carrier C) :
    w.weightedSum D' u' c = w.weightedSum D u (g₀ c) := by
  have hl : ∀ f : LocallyConstant D'.surface.carrier C,
      (f.comap ⟨H, H.continuous⟩).comap ⟨H.symm, H.symm.continuous⟩ = f := fun f =>
    LocallyConstant.ext fun x => congrArg f (H.apply_symm_apply x)
  have hr : ∀ f : LocallyConstant D.surface.carrier C,
      (f.comap ⟨H.symm, H.symm.continuous⟩).comap ⟨H, H.continuous⟩ = f := fun f =>
    LocallyConstant.ext fun x => congrArg f (H.symm_apply_apply x)
  refine Finset.sum_bij' (fun f _ => f.comap ⟨H, H.continuous⟩)
    (fun f _ => f.comap ⟨H.symm, H.symm.continuous⟩) (fun f hf => (mem_extensions D).2 ?_)
    (fun f hf => (mem_extensions D').2 (g₀.injective ?_)) (fun f _ => hl f) (fun f _ => hr f)
    fun f _ => ?_
  · rw [hg₀, (mem_extensions D').1 hf]
  · rw [← hg₀, hr, (mem_extensions D).1 hf]
  · rw [w.total_comap, ← e.prod_comp fun i => u' i (inp D' i f)]
    exact congrArg (_ * ·) (Finset.prod_congr rfl fun i _ => by rw [hu, hg])

/-- A radial diagram has the identity as its map. -/
theorem weightedSum_radial {K : SphereLink} {D : Diagram (fun _ : Unit => K) K} (hD : D.IsRadial)
    (u : LocallyConstant K.carrier C → R) (c : LocallyConstant K.carrier C) :
    w.weightedSum D (fun _ => u) c = u c := by
  refine Eq.trans (Finset.sum_congr rfl fun f _ => ?_)
    (FloerLinks.ColouringTheory.stateSum_radial hD u c)
  rw [w.total_eq_one fun c => hD.eulerCharacteristic_clopen (f.isLocallyConstant.isClopen_fiber c),
    Units.val_one, one_mul]

/-- **An insertion composes the sums.** -/
theorem weightedSum_insertion {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] {L₁ : ι₁ → SphereLink}
    {L₂ : ι₂ → SphereLink} {K : SphereLink} {D₁ : Diagram L₁ K}
    {D₂ : Diagram (fun i : Option ι₂ => i.elim K L₂) T} {D : Diagram (Sum.elim L₁ L₂) T}
    (h : IsInsertion D₁ D₂.ball D₂.surface D.ball D.surface)
    (u₁ : ∀ i, LocallyConstant (L₁ i).carrier C → R)
    (u₂ : ∀ i, LocallyConstant (L₂ i).carrier C → R) (c : LocallyConstant T.carrier C) :
    w.weightedSum D (fun i => match i with
      | .inl j => u₁ j
      | .inr j => u₂ j) c =
    w.weightedSum D₂ (fun i => match i with
      | none => w.weightedSum D₁ u₁
      | some j => u₂ j) c := by
  have hinp : ∀ f : LocallyConstant D.surface.carrier C,
      out D₁ (f.comap h.inner) = inp D₂ none (f.comap h.outer) := fun f =>
    LocallyConstant.ext fun p => congrArg f (Subtype.ext rfl)
  have htotal : ∀ f : LocallyConstant D.surface.carrier C,
      w.total f = w.total (f.comap h.outer) * w.total (f.comap h.inner) := fun f => by
      rw [total, total, total, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun c _ => ?_
      rw [h.eulerCharacteristic_clopen (Z := f ⁻¹' {c}) (f.isLocallyConstant.isClopen_fiber c),
        zpow_add]
      rfl
  simp only [weightedSum, Fintype.prod_option]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  refine Eq.trans ?_ (Finset.sum_sigma (extensions D₂ c)
    (fun f₂ => extensions D₁ (inp D₂ none f₂)) fun s => (w.total s.1 : R) *
      ((w.total s.2 : R) * (∏ i, u₁ i (inp D₁ i s.2)) * ∏ i, u₂ i (inp D₂ (some i) s.1)))
  refine Finset.sum_bij (fun f _ => ⟨f.comap h.outer, f.comap h.inner⟩) (fun f hf => ?_)
    (fun f _ g _ e => ?_) (fun s hs => ?_) fun f _ => ?_
  · exact Finset.mem_sigma.2 ⟨(mem_extensions D₂).2 ((mem_extensions D).1 hf),
      (mem_extensions D₁).2 (hinp f)⟩
  · obtain ⟨e₂, e₁⟩ := Sigma.mk.inj e
    ext z
    rcases h.2.2.1.subset z.2 with hz | ⟨x, hx, hxz⟩
    · exact congrArg (fun k : LocallyConstant D₂.surface.carrier C => k ⟨z, hz⟩) e₂
    · obtain rfl : h.inner ⟨x, hx⟩ = z := Subtype.ext hxz
      exact congrArg (fun k : LocallyConstant D₁.surface.carrier C => k ⟨x, hx⟩) (eq_of_heq e₁)
  · obtain ⟨f₂, f₁⟩ := s
    obtain ⟨h₂, h₁⟩ := Finset.mem_sigma.1 hs
    obtain ⟨f, hf₁, hf₂⟩ := h.exists_colouring f₁ f₂ ((mem_extensions D₁).1 h₁)
    refine ⟨f, (mem_extensions D).2 ?_, Sigma.ext hf₂ (heq_of_eq hf₁)⟩
    rw [← (mem_extensions D₂).1 h₂, ← hf₂]
    rfl
  · rw [Fintype.prod_sum_type, htotal, Units.val_mul, mul_assoc, mul_assoc]
    congr 3 <;> refine Finset.prod_congr rfl fun j _ => congrArg _ (LocallyConstant.ext fun p => ?_)
    · exact congrArg f (Subtype.ext (h.1 j _ (sphere_subset_closedBall (p : S3).2)))
    · exact congrArg f (Subtype.ext (h.2.1 j _ (sphere_subset_closedBall (p : S3).2)))

omit [Fintype C] [Fintype ι] in
/-- Elements of equal bidegree and values are equal in the sum. -/
theorem of_eq_of_coe_eq {K : SphereLink} {a b : ℤ × ℤ} {x : w.part K a} {y : w.part K b}
    (hab : a = b) (h : (x : LocallyConstant K.carrier C → R) = y) :
    DirectSum.of (fun p => w.part K p) a x = DirectSum.of (fun p => w.part K p) b y := by
  subst hab
  rw [Subtype.ext h]

omit [Fintype C] [Fintype ι] in
/-- Elements that are equal in the sum have equal values, in one bidegree unless they are zero. -/
theorem coe_eq_of_of_eq {K : SphereLink} {a b : ℤ × ℤ} {x : w.part K a} {y : w.part K b}
    (h : DirectSum.of (fun p => w.part K p) a x = DirectSum.of (fun p => w.part K p) b y) :
    (x : LocallyConstant K.carrier C → R) = y ∧ (a = b ∨ x = 0) := by
  rcases (DFinsupp.single_eq_single_iff (β := fun p => w.part K p) a b x y).1 h with
    ⟨rfl, hxy⟩ | ⟨rfl, rfl⟩
  · exact ⟨congrArg Subtype.val (eq_of_heq hxy), Or.inl rfl⟩
  · exact ⟨rfl, Or.inr rfl⟩

omit [Fintype C] in
/-- A bijection of colourings that commutes with permutations of the colours gives one of the
parts. -/
def partEquiv {K K' : SphereLink} (e : LocallyConstant K'.carrier C ≃ LocallyConstant K.carrier C)
    (he : ∀ c, e (c.map w.turn) = (e c).map w.turn) (p : ℤ × ℤ) : w.part K p ≃ₗ[R] w.part K' p :=
  (LinearEquiv.funCongrLeft R R e).ofSubmodules _ _ (by
    ext u
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨fun hp => by rw [hv.1 hp, map_zero], fun c => (congrArg v (he c)).trans (hv.2 _)⟩
    · intro hu
      refine ⟨fun c => u (e.symm c), ⟨fun hp => by rw [hu.1 hp]; rfl, fun c => ?_⟩,
        funext fun c => congrArg u (e.symm_apply_apply c)⟩
      refine (congrArg u (e.symm_apply_eq.2 ?_)).trans (hu.2 _)
      rw [he, e.apply_symm_apply])

/-- The parts of the links of a diffeomorphism. -/
abbrev transport {g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3} {K K' : SphereLink} (hK : K.IsMappedTo g K')
    (p : ℤ × ℤ) : w.part K p ≃ₗ[R] w.part K' p :=
  w.partEquiv (FloerLinks.ColouringTheory.pullback C g hK) (fun _ => rfl) p

/-- The maps of diagrams commute with diffeomorphisms. -/
theorem evaluation_natural [Fintype ι'] [LinearOrder ι] [LinearOrder ι'] {L' : ι' → SphereLink}
    {T' : SphereLink} (D' : Diagram L' T') (f : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4) (e : ι ≃ ι')
    {g : ι → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3} {g₀ : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    (hG : IsCarriedTo f e g D.ball L D.surface D'.ball L' D'.surface)
    (hfg₀ : ∀ p : S3, f p = g₀ p) (hT : T.IsMappedTo g₀ T') {d : ι → ℤ × ℤ} {d' : ι' → ℤ × ℤ}
    {v : ∀ i, w.part (L i) (d i)} {v' : ∀ i, w.part (L' i) (d' i)}
    (h : ∀ i, DirectSum.of (fun p => w.part (L' (e i)) p) (d' (e i)) (v' (e i)) =
      DirectSum.of (fun p => w.part (L' (e i)) p) (d i)
        (w.transport (hG.2.2.2.2.2.2 i) (d i) (v i))) :
    DirectSum.of (fun p => w.part T' p) (D'.surface.degree N d') (w.evaluation D' d' v') =
      (koszulSign e d : ℤ) • DirectSum.of (fun p => w.part T' p) (D.surface.degree N d)
        (w.transport hT _ (w.evaluation D d v)) := by
  have hv := fun i => w.coe_eq_of_of_eq (h i)
  let H : D.surface.carrier ≃ₜ D'.surface.carrier :=
    (f.toHomeomorph.image D.surface.carrier).trans (Homeomorph.setCongr hG.1)
  have key : (w.evaluation D' d' v' : LocallyConstant T'.carrier C → R) =
      w.transport hT _ (w.evaluation D d v) := by
    funext c
    rw [coe_evaluation]
    refine (w.weightedSum_congr D D' H e
      (fun i => FloerLinks.ColouringTheory.pullback C (g i) (hG.2.2.2.2.2.2 i))
      (fun i k => LocallyConstant.ext fun p => congrArg k (Subtype.ext (hG.2.2.2.2.1 i p)))
      (FloerLinks.ColouringTheory.pullback C g₀ hT)
      (fun k => LocallyConstant.ext fun p => congrArg k (Subtype.ext (hfg₀ p)))
      (fun i k => congrFun (hv i).1 k) c).trans ?_
    exact (congrFun (w.coe_evaluation D d v) _).symm
  by_cases hz : ∀ i, (d i).1 = 0 ∧ d' (e i) = d i
  · have hsign : koszulSign e d = 1 := koszulSign_eq_one fun i j _ _ => by
      rw [(hz i).1, zero_mul]
      exact Even.zero
    have hdeg : D'.surface.degree N d' = D.surface.degree N d := by
      rw [Surface.degree, Surface.degree, ← eulerCharacteristic_eq_of_homeomorph H,
        ← e.sum_comp d', Finset.sum_congr rfl fun i _ => (hz i).2]
    rw [hsign, Units.val_one, one_smul]
    exact w.of_eq_of_coe_eq hdeg key
  · obtain ⟨i, hi⟩ := not_forall.1 hz
    have hvi : v i = 0 := by
      rcases not_and_or.1 hi with hi | hi
      · exact Subtype.ext ((v i).2.1 hi)
      · have h0 := ((hv i).2.resolve_left hi)
        have h1 : w.transport (hG.2.2.2.2.2.2 i) (d i) (v i) = 0 :=
          Subtype.ext ((hv i).1.symm.trans (congrArg Subtype.val h0))
        exact (LinearEquiv.map_eq_zero_iff _).1 h1
    have h0 : w.transport hT _ (w.evaluation D d v) = 0 := (congrArg (w.transport hT _)
      (MultilinearMap.map_coord_zero _ i hvi)).trans (LinearEquiv.map_zero _)
    have h1 : w.evaluation D' d' v' = 0 := Subtype.ext (key.trans (congrArg Subtype.val h0))
    exact ((congrArg _ h1).trans (map_zero _)).trans
      ((congrArg _ ((congrArg _ h0).trans (map_zero _))).trans (smul_zero _)).symm

/-- **The lasagna algebra of weighted colourings.** -/
def theory : Theory.{0} R N where
  space K p := ModuleCat.of R (w.part K p)
  transport g _ K K' hK p := w.transport hK p
  transport_refl' _ _ _ _ x := Subtype.ext (funext fun c =>
    congrArg x.1 (LocallyConstant.ext fun _ => rfl))
  transport_trans' _ _ _ _ _ _ _ _ _ _ _ _ x :=
    Subtype.ext (funext fun c => congrArg x.1 (LocallyConstant.ext fun _ => rfl))
  evaluate D d := w.evaluation D d
  evaluate_isotopic' := by
    intro ι _ _ L T D D' h d v
    obtain ⟨hb, F, -, -, -, hfix, hc, -⟩ := h
    let H : D.surface.carrier ≃ₜ D'.surface.carrier :=
      ((F 1).toHomeomorph.image D.surface.carrier).trans (Homeomorph.setCongr hc)
    refine w.of_eq_of_coe_eq (by rw [Surface.degree, Surface.degree,
      eulerCharacteristic_eq_of_homeomorph H]) ?_
    rw [coe_evaluation, coe_evaluation]
    funext c
    refine w.weightedSum_congr D D' H (Equiv.refl ι) (fun _ c => c) (fun i f => ?_) (Equiv.refl _)
      (fun f => ?_) (fun _ _ => rfl) c
    · exact LocallyConstant.ext fun p => congrArg f (Subtype.ext
        (((hfix 1 p).2 i).trans (hb i _ (sphere_subset_closedBall (p : S3).2))))
    · exact LocallyConstant.ext fun p => congrArg f (Subtype.ext (hfix 1 p).1)
  evaluate_natural' D D' f e _ _ hG _ _ hfg₀ _ hT _ _ _ _ h :=
    w.evaluation_natural D D' f e hG hfg₀ hT h
  evaluate_radial' := by
    intro K D hD p x
    refine w.of_eq_of_coe_eq
      (by simp [Surface.degree, ShiftedTheory.eulerCharacteristic_of_isRadial hD]) ?_
    rw [coe_evaluation]
    exact funext fun c => w.weightedSum_radial hD _ c
  evaluate_comp' := by
    intro ι₁ ι₂ _ _ _ _ L₁ L₂ K T D₁ D₂ D hins d₁ d₂ v₁ v₂
    refine w.of_eq_of_coe_eq ?_ ?_
    · simp only [Surface.degree, ShiftedTheory.eulerCharacteristic_insertion D₁ D₂ D hins,
        Fintype.sum_sum_type, Fintype.sum_option, Sum.elim_inl, Sum.elim_inr, Option.elim_none,
        Option.elim_some, mul_add, Prod.ext_iff, Prod.fst_add, Prod.snd_add]
      constructor <;> ring
    · rw [coe_evaluation, coe_evaluation]
      funext c
      refine Eq.trans ?_ ((w.weightedSum_insertion hins (fun i => (v₁ i).1)
        (fun i => (v₂ i).1) c).trans ?_)
      · congr 1
        funext i
        rcases i with i | i <;> rfl
      · congr 1
        funext i
        rcases i with _ | i
        · exact (w.coe_evaluation D₁ d₁ v₁).symm
        · rfl

end ColourWeights

end Lasagna

end
