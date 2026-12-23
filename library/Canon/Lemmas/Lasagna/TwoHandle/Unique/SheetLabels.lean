/-
The labels of the sheets of a surface, and sheets that depend on a time.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Exists.Sheets
import Canon.Lemmas.Lasagna.TwoHandle.Fold.Patch

/-!
# Labels of sheets

Two families of sheets of one surface are the same up to a bijection of the strands that keeps
components and directions, so sheets which depend on a time over two open intervals continue one
another.

## Main definitions

* `Lasagna.HandleChart.IsSheetsOn`: sheets of the stages of a family of diffeomorphisms.

## Main results

* `Lasagna.HandleChart.IsSheets.exists_equiv`: the bijection of the strands.
* `Lasagna.HandleChart.IsSheetsOn.exists_union`: sheets continued.
* `Lasagna.exists_cablePerm`: such a bijection is given by a permutation of the copies.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Filter

noncomputable section

namespace Lasagna

/-- Of finitely many distinct continuous functions, the one that equals `f` at a point of a
connected open set equals it on the set, if some does everywhere. -/
theorem eqOn_of_exists_eq {X Y β : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    [Finite β] {P : Set X} (hP : IsPreconnected P) (hPo : IsOpen P) {f : X → Y} {g : β → X → Y}
    (hf : ContinuousOn f P) (hg : ∀ b, ContinuousOn (g b) P)
    (hex : ∀ x ∈ P, ∃ b, g b x = f x) (hinj : ∀ x ∈ P, ∀ b b', g b x = g b' x → b = b')
    {x₀ : X} (hx₀ : x₀ ∈ P) {b₀ : β} (h0 : g b₀ x₀ = f x₀) : EqOn (g b₀) f P := by
  have hop : ∀ b, IsOpen {x ∈ P | g b x ≠ f x} := fun b => by
    have h : ContinuousOn (fun x => (g b x, f x)) P := (hg b).prodMk hf
    exact h.isOpen_inter_preimage hPo isClosed_diagonal.isOpen_compl
  have hu : IsOpen (P ∩ ⋂ b ∈ {b | b ≠ b₀}, {x ∈ P | g b x ≠ f x}) :=
    hPo.inter ((Set.toFinite _).isOpen_biInter fun b _ => hop b)
  have hsub : P ⊆ P ∩ ⋂ b ∈ {b | b ≠ b₀}, {x ∈ P | g b x ≠ f x} := by
    refine hP.subset_left_of_subset_union hu (hop b₀) (disjoint_left.2 ?_) (fun x hx => ?_)
      ⟨x₀, hx₀, hx₀, mem_iInter₂.2 fun b hb => ⟨hx₀, fun e => hb
        (hinj x₀ hx₀ b b₀ (e.trans h0.symm))⟩⟩
    · rintro x ⟨hx, hxu⟩ ⟨-, hne⟩
      obtain ⟨b, hb⟩ := hex x hx
      exact ((mem_iInter₂.1 hxu b fun e => hne (e ▸ hb)).2 hb :)
    · by_cases he : g b₀ x = f x
      · exact Or.inl ⟨hx, mem_iInter₂.2 fun b hb => ⟨hx, fun e => hb
          (hinj x hx b b₀ (e.trans he.symm))⟩⟩
      · exact Or.inr ⟨hx, he⟩
  intro x hx
  obtain ⟨b, hb⟩ := hex x hx
  by_contra hne
  exact (mem_iInter₂.1 (hsub hx).2 b fun e => hne (e ▸ hb)).2 hb

variable {m : ℕ} {k k' : (Fin m → ℕ) × (Fin m → ℕ)}

/-- A bijection of strands which keeps components and directions sends copies directed like the
component to such copies, and the others to the others. -/
theorem exists_copy_eq (e : Strand k → Strand k')
    (he : ∀ a, (e a).1 = a.1 ∧ (e a).direction = a.direction) (i : Fin m) :
    (∀ j, ∃ j', e ⟨i, .inl j⟩ = ⟨i, .inl j'⟩) ∧ ∀ j, ∃ j', e ⟨i, .inr j⟩ = ⟨i, .inr j'⟩ := by
  constructor <;> intro j
  · obtain ⟨h1, h2⟩ := he ⟨i, .inl j⟩
    generalize e ⟨i, .inl j⟩ = b at h1 h2 ⊢
    obtain ⟨l, x | x⟩ := b
    · obtain rfl : l = i := h1
      exact ⟨x, rfl⟩
    · norm_num [Strand.direction] at h2
  · obtain ⟨h1, h2⟩ := he ⟨i, .inr j⟩
    generalize e ⟨i, .inr j⟩ = b at h1 h2 ⊢
    obtain ⟨l, x | x⟩ := b
    · norm_num [Strand.direction] at h2
    · obtain rfl : l = i := h1
      exact ⟨x, rfl⟩

/-- Cables with strands in bijection, components and directions kept, have equal multiplicities. -/
theorem eq_of_strand_equiv (e : Strand k ≃ Strand k')
    (he : ∀ a, (e a).1 = a.1 ∧ (e a).direction = a.direction) : k' = k := by
  have key : ∀ {k k' : (Fin m → ℕ) × (Fin m → ℕ)} (e : Strand k ≃ Strand k'),
      (∀ a, (e a).1 = a.1 ∧ (e a).direction = a.direction) →
        ∀ i, k.1 i ≤ k'.1 i ∧ k.2 i ≤ k'.2 i := by
    intro k k' e he i
    choose f hf using (exists_copy_eq e he i).1
    choose f' hf' using (exists_copy_eq e he i).2
    have h1 := Fintype.card_le_of_injective f fun x y hxy =>
      Sum.inl_injective (eq_of_heq (Sigma.mk.inj_iff.1 (e.injective ((hf x).trans (hxy ▸ (hf y).symm)))).2)
    have h2 := Fintype.card_le_of_injective f' fun x y hxy =>
      Sum.inr_injective (eq_of_heq (Sigma.mk.inj_iff.1 (e.injective ((hf' x).trans (hxy ▸ (hf' y).symm)))).2)
    simp only [Fintype.card_fin] at h1 h2
    exact ⟨h1, h2⟩
  have h' := key e.symm fun b => by
    have := he (e.symm b)
    rw [e.apply_symm_apply] at this
    exact ⟨this.1.symm, this.2.symm⟩
  exact Prod.ext (funext fun i => le_antisymm (h' i).1 (key e he i).1)
    (funext fun i => le_antisymm (h' i).2 (key e he i).2)

/-- A bijection of the strands of a cable which keeps components and directions is given by a
permutation of the copies. -/
theorem exists_cablePerm (e : Strand k ≃ Strand k)
    (he : ∀ a, (e a).1 = a.1 ∧ (e a).direction = a.direction) :
    ∃ σ : CablePerm k, ∀ a, σ.onStrands a = e a := by
  choose f hf using fun i => (exists_copy_eq e he i).1
  choose f' hf' using fun i => (exists_copy_eq e he i).2
  have hi : ∀ i, Injective (f i) := fun i x y hxy =>
    Sum.inl_injective (eq_of_heq (Sigma.mk.inj_iff.1 (e.injective ((hf i x).trans (hxy ▸ (hf i y).symm)))).2)
  have hi' : ∀ i, Injective (f' i) := fun i x y hxy =>
    Sum.inr_injective (eq_of_heq (Sigma.mk.inj_iff.1 (e.injective ((hf' i x).trans (hxy ▸ (hf' i y).symm)))).2)
  refine ⟨fun i => (Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (hi i)),
    Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (hi' i))), ?_⟩
  rintro ⟨i, j | j⟩
  · rw [hf i j]; rfl
  · rw [hf' i j]; rfl

variable {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] {o : Manifold.Orientation (𝓡∂ 4) W}
  {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W}

namespace HandleChart

variable (H : HandleChart o g η T)

omit [T2Space W] in
/-- Vectors at a point of a chart are determined by their images. -/
theorem push_injective (i : Fin m) {q : ℂ × ℂ} (hq : q ∈ handleDomain) :
    Injective (H.push i q) := fun _ _ h =>
  (H.bijective_mfderiv i hq).1 (congrArg (fun x : TangentBundle (𝓡∂ 4) W =>
    (x.2 : EuclideanSpace ℝ (Fin 4))) h)

omit [T2Space W] in
/-- The differential of a map of `W` read in the charts. -/
theorem tangentMap_push_eq {φ : W → W} {i j : Fin m} {Ψ : ℂ × ℂ → ℂ × ℂ}
    {D : ℂ × ℂ →L[ℝ] ℂ × ℂ} {q : ℂ × ℂ} (hq : q ∈ handleDomain) (hq' : Ψ q ∈ handleDomain)
    (hφ : MDifferentiableAt (𝓡∂ 4) (𝓡∂ 4) φ (H i q)) (hΨ : HasFDerivAt Ψ D q)
    (he : (fun p => φ (H i p)) =ᶠ[𝓝 q] fun p => H j (Ψ p)) (v : ℂ × ℂ) :
    tangentMap (𝓡∂ 4) (𝓡∂ 4) φ (H.push i q v) = H.push j (Ψ q) (D v) := by
  have hd : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (H i) q :=
    (H.isLocalDiffeomorphAt' i q hq).mdifferentiableAt (by simp)
  have hd' : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (H j) (Ψ q) :=
    (H.isLocalDiffeomorphAt' j _ hq').mdifferentiableAt (by simp)
  simp only [push]
  rw [← tangentMap_comp_at (⟨q, v⟩ : TangentBundle 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ)) hφ hd]
  have h1 : tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (φ ∘ H i) ⟨q, v⟩ =
      tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (H j ∘ Ψ) ⟨q, v⟩ := by
    simp only [tangentMap, Function.comp_apply]
    exact Bundle.TotalSpace.ext he.eq_of_nhds
      (heq_of_eq (by
        rw [Filter.EventuallyEq.mfderiv_eq (show φ ∘ H i =ᶠ[𝓝 q] H j ∘ Ψ from he)]
        rfl))
  rw [h1, tangentMap_comp_at (⟨q, v⟩ : TangentBundle 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ)) hd'
    hΨ.differentiableAt.mdifferentiableAt]
  congr 1
  simp [tangentMap, mfderiv_eq_fderiv, hΨ.fderiv]
  rfl

variable {H} {ε ε' : ℝ} {S S' : Surface (𝓡∂ 4) W} {z : Strand k → ℂ → ℂ}
  {ν : Strand k → ℂ → ℂ × ℂ} {z' : Strand k' → ℂ → ℂ} {ν' : Strand k' → ℂ → ℂ × ℂ}

/-- Sheets only depend on the points, positive bases and field of the surface. -/
theorem IsSheets.of_eq (h : H.IsSheets ε S z ν) (hc : S'.carrier = S.carrier)
    (hf : S'.frames = S.frames) (hn : S'.normal = S.normal) : H.IsSheets ε S' z ν :=
  ⟨h.pos, h.le_one, h.contDiffOn, h.contDiffOn_field, h.norm_lt, h.injective, h.field_ne,
    fun i w hw x hx => by rw [hc]; exact h.carrier_iff i w hw x hx,
    fun a w hw q hq => by rw [hf]; exact h.frames_iff a w hw q hq,
    fun a w hw x hx => by rw [hn]; exact h.normal_iff a w hw x hx⟩

/-- Sheets with their labels changed. -/
theorem IsSheets.relabel (h : H.IsSheets ε S z ν) (e : Strand k' ≃ Strand k)
    (he : ∀ a, (e a).1 = a.1 ∧ (e a).direction = a.direction) :
    H.IsSheets ε S (fun a => z (e a)) fun a => ν (e a) := by
  refine ⟨h.pos, h.le_one, fun a => h.contDiffOn _, fun a => h.contDiffOn_field _,
    fun a w hw => h.norm_lt _ w hw, fun a b w hw hab e' => ?_, fun a w hw => h.field_ne _ w hw,
    fun i w hw x hx => ?_, fun a w hw q hq => ?_, fun a w hw x hx => ?_⟩
  · exact e.injective (h.injective _ _ w hw (by rw [(he a).1, (he b).1, hab]) e')
  · rw [h.carrier_iff i w hw x hx, e.surjective.exists]
    exact exists_congr fun a => by rw [(he a).1]
  · have := h.frames_iff (e a) w hw q (by rwa [(he a).1])
    simpa only [(he a).1, (he a).2] using this
  · have := h.normal_iff (e a) w hw x (by rwa [(he a).1])
    simpa only [(he a).1] using this

/-- Sheets of one surface have equal fields where they are equal. -/
theorem IsSheets.field_eq (h : H.IsSheets ε S z ν) (h' : H.IsSheets ε' S z' ν') {a : Strand k}
    {b : Strand k'} (hab : b.1 = a.1) {w : ℂ} (hw : w ∈ ball (0 : ℂ) ε)
    (hw' : w ∈ ball (0 : ℂ) ε') (he : z' b w = z a w) : ν' b w = ν a w := by
  have hm := (h.normal_iff a w hw _ rfl).2 rfl
  have := (h'.normal_iff b w hw' (H.push a.1 (w, z a w) (ν a w)) (by rw [hab, he]; rfl)).1 hm
  rw [hab, he] at this
  exact (H.push_injective a.1 (handleTube_subset h.le_one (h.mem_tube a hw)) this).symm

/-- **The labels.**  Sheets of one surface correspond at the cocores, components and directions
kept. -/
theorem IsSheets.exists_equiv (h : H.IsSheets ε S z ν) (h' : H.IsSheets ε' S z' ν') :
    ∃ e : Strand k ≃ Strand k',
      ∀ a, ((e a).1 = a.1 ∧ (e a).direction = a.direction) ∧ z' (e a) 0 = z a 0 := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) ε := mem_ball_self h.pos
  have h0' : (0 : ℂ) ∈ ball (0 : ℂ) ε' := mem_ball_self h'.pos
  have hex : ∀ a, ∃ b : Strand k', b.1 = a.1 ∧ z' b 0 = z a 0 := fun a =>
    (h'.carrier_iff a.1 0 h0' _ (h.norm_lt a 0 h0)).1
      ((h.carrier_iff a.1 0 h0 _ (h.norm_lt a 0 h0)).2 ⟨a, rfl, rfl⟩)
  choose e he₁ he₂ using hex
  have hinj : Injective e := fun a b hab =>
    h.injective a b 0 h0 (by rw [← he₁ a, ← he₁ b, hab]) (by rw [← he₂ a, ← he₂ b, hab])
  have hsurj : Surjective e := fun b => by
    obtain ⟨a, ha, hza⟩ := (h.carrier_iff b.1 0 h0 _ (h'.norm_lt b 0 h0')).1
      ((h'.carrier_iff b.1 0 h0' _ (h'.norm_lt b 0 h0')).2 ⟨b, rfl, rfl⟩)
    exact ⟨a, h'.injective _ _ 0 h0' ((he₁ a).trans ha) ((he₂ a).trans hza)⟩
  refine ⟨Equiv.ofBijective e ⟨hinj, hsurj⟩, fun a => ⟨⟨he₁ a, ?_⟩, he₂ a⟩⟩
  show (e a).direction = a.direction
  set q := (H.push a.1 (0, z a 0) (1, fderiv ℝ (z a) 0 1),
    H.push a.1 (0, z a 0) (-(a.direction : ℂ) * Complex.I,
      fderiv ℝ (z a) 0 (-(a.direction : ℂ) * Complex.I)))
  have hq : q ∈ S.frames := (h.frames_iff a 0 h0 q rfl).2 ⟨_, _, by
    rcases a.direction_eq with hd | hd <;> norm_num [hd], rfl⟩
  obtain ⟨u, v, huv, he⟩ := (h'.frames_iff (e a) 0 h0' q (by rw [he₁, he₂]; rfl)).1 hq
  rw [he₁, he₂] at he
  have hdom := handleTube_subset h.le_one (h.mem_tube a h0)
  have hu := congrArg Prod.fst (H.push_injective a.1 hdom (congrArg Prod.fst he))
  have hv := congrArg Prod.fst (H.push_injective a.1 hdom (congrArg Prod.snd he))
  simp only at hu hv
  rw [← hu, ← hv] at huv
  rcases a.direction_eq with hd | hd <;> rcases (e a).direction_eq with hd' | hd' <;>
    rw [hd, hd'] at huv ⊢ <;> norm_num at huv

variable (H)

/-- Over the times in `I` the stages `S.push (θ t)` have sheets that depend smoothly on the time,
and the images of the sets `B j` are off the tubes. -/
structure IsSheetsOn {ι : Type} {k : (Fin m → ℕ) × (Fin m → ℕ)}
    (θ : ℝ → W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W) (S : Surface (𝓡∂ 4) W) (B : ι → Set W) (I : Set ℝ) (ε : ℝ)
    (z : ℝ → Strand k → ℂ → ℂ) (ν : ℝ → Strand k → ℂ → ℂ × ℂ) : Prop where
  /-- The sheets are smooth in time and place. -/
  contDiffOn : ∀ a, ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => z p.1 a p.2) (I ×ˢ ball 0 ε)
  /-- The fields are smooth in time and place. -/
  contDiffOn_field : ∀ a, ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => ν p.1 a p.2) (I ×ˢ ball 0 ε)
  /-- They are the sheets of the stages. -/
  isSheets : ∀ t ∈ I, H.IsSheets ε (S.push (θ t)) (z t) (ν t)
  /-- The images of the sets are off the tubes. -/
  notMem : ∀ t ∈ I, ∀ j i, ∀ q ∈ handleTube ε, H i q ∉ θ t '' B j

variable {H} {ι : Type} {θ : ℝ → W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W} {B : ι → Set W} {I J : Set ℝ}
  {Z : ℝ → Strand k → ℂ → ℂ} {N : ℝ → Strand k → ℂ → ℂ × ℂ} {Z' : ℝ → Strand k' → ℂ → ℂ}
  {N' : ℝ → Strand k' → ℂ → ℂ × ℂ}

/-- **Sheets continued.**  Sheets over two open intervals which meet give sheets over their union,
those over the first one kept. -/
theorem IsSheetsOn.exists_union (hA : H.IsSheetsOn θ S B I ε Z N)
    (hB : H.IsSheetsOn θ S B J ε' Z' N') (hI : IsOpen I) (hJ : IsOpen J)
    (hc : IsPreconnected (I ∩ J)) {t₁ : ℝ} (ht₁ : t₁ ∈ I ∩ J) :
    ∃ (Z'' : ℝ → Strand k → ℂ → ℂ) (N'' : ℝ → Strand k → ℂ → ℂ × ℂ),
      H.IsSheetsOn θ S B (I ∪ J) (min ε ε') Z'' N'' ∧ ∀ t ∈ I, Z'' t = Z t ∧ N'' t = N t := by
  classical
  obtain ⟨e, he⟩ := (hA.isSheets t₁ ht₁.1).exists_equiv (hB.isSheets t₁ ht₁.2)
  set ρ := min ε ε'
  have hρ : 0 < ρ := lt_min (hA.isSheets t₁ ht₁.1).pos (hB.isSheets t₁ ht₁.2).pos
  have hρA : ball (0 : ℂ) ρ ⊆ ball 0 ε := ball_subset_ball (min_le_left _ _)
  have hρB : ball (0 : ℂ) ρ ⊆ ball 0 ε' := ball_subset_ball (min_le_right _ _)
  have heq : ∀ (a : Strand k), ∀ t ∈ I ∩ J, ∀ w ∈ ball (0 : ℂ) ρ,
      Z' t (e a) w = Z t a w ∧ N' t (e a) w = N t a w := by
    intro a t ht w hw
    have h : EqOn (fun p : ℝ × ℂ => Z' p.1 (e a) p.2) (fun p => Z p.1 a p.2)
        ((I ∩ J) ×ˢ ball (0 : ℂ) ρ) := by
      refine eqOn_of_exists_eq (β := {b : Strand k' // b.1 = a.1})
        (g := fun b p => Z' p.1 b.1 p.2) (b₀ := ⟨e a, (he a).1.1⟩) (x₀ := (t₁, 0))
        (hc.prod (convex_ball (0 : ℂ) ρ).isPreconnected) ((hI.inter hJ).prod isOpen_ball)
        ((hA.contDiffOn a).continuousOn.mono (prod_mono inter_subset_left hρA))
        (fun b => (hB.contDiffOn b.1).continuousOn.mono (prod_mono inter_subset_right hρB))
        (fun p hp => ?_) (fun p hp b b' hbb => ?_) ⟨ht₁, mem_ball_self hρ⟩ (he a).2
      · have hA' := hA.isSheets p.1 hp.1.1
        have hm := (hA'.carrier_iff a.1 p.2 (hρA hp.2) _ (hA'.norm_lt a p.2 (hρA hp.2))).2
          ⟨a, rfl, rfl⟩
        obtain ⟨b, hb, hbz⟩ := ((hB.isSheets p.1 hp.1.2).carrier_iff a.1 p.2 (hρB hp.2) _
          (hA'.norm_lt a p.2 (hρA hp.2))).1 hm
        exact ⟨⟨b, hb⟩, hbz⟩
      · exact Subtype.ext ((hB.isSheets p.1 hp.1.2).injective _ _ p.2 (hρB hp.2)
          (b.2.trans b'.2.symm) hbb)
    have h1 := h (show ((t, w) : ℝ × ℂ) ∈ _ from ⟨ht, hw⟩)
    exact ⟨h1, (hA.isSheets t ht.1).field_eq (hB.isSheets t ht.2) (he a).1.1 (hρA hw) (hρB hw) h1⟩
  let Z'' : ℝ → Strand k → ℂ → ℂ := fun t a => if t ∈ I then Z t a else Z' t (e a)
  let N'' : ℝ → Strand k → ℂ → ℂ × ℂ := fun t a => if t ∈ I then N t a else N' t (e a)
  have hsm : ∀ (a : Strand k) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (f : ℝ → Strand k → ℂ → F) (f' : ℝ → Strand k' → ℂ → F),
      ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => f p.1 a p.2) (I ×ˢ ball 0 ε) →
      ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => f' p.1 (e a) p.2) (J ×ˢ ball 0 ε') →
      (∀ t ∈ I ∩ J, ∀ w ∈ ball (0 : ℂ) ρ, f' t (e a) w = f t a w) →
      ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => (if p.1 ∈ I then f p.1 a else f' p.1 (e a)) p.2)
        ((I ∪ J) ×ˢ ball 0 ρ) := by
    intro a F _ _ f f' hf hf' hff p hp
    apply ContDiffAt.contDiffWithinAt
    rcases hp.1 with h | h
    · refine ((hf.contDiffAt ((hI.prod isOpen_ball).mem_nhds ⟨h, hρA hp.2⟩))).congr_of_eventuallyEq
        ?_
      filter_upwards [(hI.prod isOpen_ball).mem_nhds (show p ∈ I ×ˢ ball 0 ρ from ⟨h, hp.2⟩)]
        with q hq
      simp only [if_pos hq.1]
    · refine ((hf'.contDiffAt ((hJ.prod isOpen_ball).mem_nhds ⟨h, hρB hp.2⟩))).congr_of_eventuallyEq
        ?_
      filter_upwards [(hJ.prod isOpen_ball).mem_nhds (show p ∈ J ×ˢ ball 0 ρ from ⟨h, hp.2⟩)]
        with q hq
      by_cases hqI : q.1 ∈ I
      · simp only [if_pos hqI]
        exact (hff _ ⟨hqI, hq.1⟩ _ hq.2).symm
      · simp only [if_neg hqI]
  refine ⟨Z'', N'', ⟨fun a => hsm a Z Z' (hA.contDiffOn a) (hB.contDiffOn (e a))
      fun t ht w hw => (heq a t ht w hw).1,
    fun a => hsm a N N' (hA.contDiffOn_field a) (hB.contDiffOn_field (e a))
      fun t ht w hw => (heq a t ht w hw).2, fun t ht => ?_, fun t ht j i q hq => ?_⟩,
    fun t ht => ⟨funext fun a => if_pos ht, funext fun a => if_pos ht⟩⟩
  · by_cases hI' : t ∈ I
    · simp only [Z'', N'', if_pos hI']
      exact (hA.isSheets t hI').mono hρ (min_le_left _ _)
    · simp only [Z'', N'', if_neg hI']
      exact ((hB.isSheets t (ht.resolve_left hI')).mono hρ (min_le_right _ _)).relabel e
        fun a => (he a).1
  · rcases ht with ht | ht
    · exact hA.notMem t ht j i q ⟨hρA hq.1, hq.2⟩
    · exact hB.notMem t ht j i q ⟨hρB hq.1, hq.2⟩

end HandleChart

end Lasagna

end
