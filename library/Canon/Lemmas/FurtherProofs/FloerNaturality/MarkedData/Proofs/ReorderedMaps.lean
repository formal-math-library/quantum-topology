/-
Maps of changes of circles, and antichains of domains, for circles in another order.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.Proofs.ReorderedMulti

/-!
# Maps of changes of circles for reordered circles

When the families of a multi-diagram are numbered anew and their circles are taken in another order
and with other parametrisations, the numbers of discs, regular paths, antichains of domains and all
maps of changes of circles are those of the first multi-diagram.

## Main results

* `FurtherProofs.FloerNaturality.AreFamilies.isRegularPath_of_reorderedData`: regular paths.
* `FurtherProofs.FloerNaturality.AreFamilies.isProductSetting_of_multi`: antichains of domains.
* `FurtherProofs.FloerNaturality.AreFamilies.exists_isUpperMap`,
  `FurtherProofs.FloerNaturality.AreFamilies.exists_isLowerMap`: the maps.
-/

open Set Function HeegaardFloer FloerAnalysis FloerTheory.BorderedUniqueness
  FurtherTheory.FloerNaturality
open FurtherTheory.FloerNaturality.Associativity (discs)
open FloerTheory.TriangleEdges (cornerSum)
open scoped ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- The circles of a family in another order fill the same set. -/
theorem curveUnion_of_perm {S : Type*} {d : ℕ} {a a' : Fin d → Set S} {π : Equiv.Perm (Fin d)}
    (ha : ∀ k, a' k = a (π k)) : curveUnion a' = curveUnion a :=
  (iUnion_congr ha).trans (π.surjective.iUnion_comp a)

/-- The preimage of a set under a bijection whose inverse is given there. -/
theorem preimage_eq_of_equiv {A B : Type*} (r : A ≃ B) {S : Set B} {T : Set A} (e : S ≃ T)
    (he : ∀ x, r (e x) = x) : r ⁻¹' S = T :=
  Subset.antisymm (fun y hy => r.injective (he ⟨r y, hy⟩) ▸ (e ⟨r y, hy⟩).2) fun y hy => by
    obtain ⟨x, hx⟩ := e.surjective ⟨y, hy⟩
    obtain rfl : (e x).1 = y := congrArg Subtype.val hx
    exact mem_preimage.2 ((he x).symm ▸ x.2)

variable {N N₁ : ℕ} {M : MultiDiagram N₁} {a b : Fin N₁} {hab : a ≠ b}
  {c : Fin N → Fin M.d → Circle → M.Surface} (h : AreFamilies (M.pair a b hab) c)
  {ι : Fin N → Fin N₁} {π : Fin N → Equiv.Perm (Fin M.d)}
  (hπ : ∀ i k, range (c i k) = range (M.curve (ι i) (π i k))) {i j l : Fin N} {m : Fin M.k}
  {f f₁ f₂ : Flavour}

/-- The numbers of discs are the same. -/
theorem AreFamilies.discs_reorderedPoint (P : M.PathOn) (x y : M.Generator (ι i) (ι j)) (n : ℤ) :
    discs (D := h.multi) m P (h.reorderedPoint hπ i j x) (h.reorderedPoint hπ i j y) n =
      discs m P x y n :=
  levelCount_of_perm (hπ i) (hπ j) (M.w m) P x.1 y.1 n

/-- Torsion generators are the same. -/
theorem AreFamilies.preimage_torsionGenerators (m : Fin M.k) (i j : Fin N) :
    h.reorderedPoint hπ i j ⁻¹' torsionGenerators h.multi m i j =
      torsionGenerators M m (ι i) (ι j) :=
  ext fun y => isTorsionGenerator_perm_iff (hπ i) (hπ j) (h.reorderedPoint hπ i j) (fun _ => rfl) y

/-- Antichains of domains of discs are the same. -/
theorem AreFamilies.isDiscSetting_of_multi {hij : i ≠ j} (hij' : ι i ≠ ι j)
    {S : Set (h.multi.Generator i j)} (H : IsDiscSetting (h.multi.pair i j hij) f S) :
    IsDiscSetting (M.pair (ι i) (ι j) hij') f (h.reorderedPoint hπ i j ⁻¹' S) := by
  have hU : ∀ i, curveUnion (range ∘ c i) = curveUnion (range ∘ M.curve (ι i)) := fun i =>
    curveUnion_of_perm (hπ i)
  have hT : ∀ i, torus (range ∘ c i) = torus (range ∘ M.curve (ι i)) := fun i =>
    torus_eq_of_perm (hπ i)
  have hoff : offCurves (range ∘ M.curve (ι i)) (range ∘ M.curve (ι j)) =
      offCurves (range ∘ c i) (range ∘ c j) := by rw [offCurves, offCurves, hU, hU]
  have key : ∀ {x y : SymmetricProductSpace M.Surface M.d}
      (φ : WhitneyClass (torus (range ∘ M.curve (ι i))) (torus (range ∘ M.curve (ι j))) x y),
      ∃ ψ : WhitneyClass (torus (range ∘ c i)) (torus (range ∘ c j)) x y,
        (∀ μ, IsMaslovIndex (range ∘ M.curve (ι i)) (range ∘ M.curve (ι j)) φ μ →
          IsMaslovIndex (range ∘ c i) (range ∘ c j) ψ μ) ∧
        ∀ g, IsDomain (range ∘ M.curve (ι i)) (range ∘ M.curve (ι j)) φ g →
          IsDomain (range ∘ c i) (range ∘ c j) ψ g := by
    intro x y φ
    induction φ using Quot.ind with
    | mk u =>
      obtain ⟨u, hu⟩ := u
      have hu' := hu
      rw [← hT, ← hT] at hu'
      have hiff := isMaslovIndex_perm_iff (hπ i) (hπ j) rfl rfl hu hu'
      exact ⟨_, fun μ => (hiff.1 μ).2, fun g hg p hp n =>
        (hiff.2 p n).trans (hg p (hoff ▸ hp) n)⟩
  refine ⟨fun x y ⟨φ⟩ => H.closed (h.reorderedPoint hπ i j x) (h.reorderedPoint hπ i j y)
    ⟨(key φ).choose⟩, ?_, fun hf => ?_⟩
  · intro x hx y hy φ φ' g g' μ hμ hμ' hg hg' hw hle q hq
    obtain ⟨ψ, h1, h2⟩ := key φ
    obtain ⟨ψ', h1', h2'⟩ := key φ'
    exact H.antichain _ hx _ hy ψ ψ' g g' μ (h1 μ hμ) (h1' μ hμ') (h2 g hg) (h2' g' hg') hw
      (fun q hq => hle q (hoff.symm.subset hq)) q (hoff.subset hq)
  · intro x hx y hy φ φ' g g' μ hμ hμ' hg hg' hle q hq
    obtain ⟨ψ, h1, h2⟩ := key φ
    obtain ⟨ψ', h1', h2'⟩ := key φ'
    exact H.strong hf _ hx _ hy ψ ψ' g g' μ (h1 μ hμ) (h1' μ hμ') (h2 g hg) (h2' g' hg')
      (fun q hq => hle q (hoff.symm.subset hq)) q (hoff.subset hq)

/-- **Antichains of domains at the corners of triangles** are the same. -/
theorem AreFamilies.isProductSetting_of_multi (hι : Bijective ι) {S₁ : Set (h.multi.Generator i j)}
    {S₂ : Set (h.multi.Generator j l)} {S₃ : Set (h.multi.Generator i l)}
    (H : IsProductSetting h.multi m f₁ f₂ f S₁ S₂ S₃) :
    IsProductSetting M m f₁ f₂ f (h.reorderedPoint hπ i j ⁻¹' S₁) (h.reorderedPoint hπ j l ⁻¹' S₂)
      (h.reorderedPoint hπ i l ⁻¹' S₃) := by
  have hU : ⋃ i, familySet M.curve i = ⋃ i, familySet c i := by
    rw [← hι.2.iUnion_comp]
    exact (iUnion_congr fun i => curveUnion_of_perm (hπ i)).symm
  have hT : ∀ i, torus (range ∘ c i) = torus (range ∘ M.curve (ι i)) := fun i =>
    torus_eq_of_perm (hπ i)
  have key : ∀ {x y v : SymmetricProductSpace M.Surface M.d}
      (ψ : TriangleClass (torus (range ∘ M.curve (ι i))) (torus (range ∘ M.curve (ι j)))
        (torus (range ∘ M.curve (ι l))) x y v),
      ∃ ψ' : TriangleClass (torus (range ∘ c i)) (torus (range ∘ c j)) (torus (range ∘ c l)) x y v,
      (∀ μ, IsTriangleIndex (range ∘ M.curve (ι i)) (range ∘ M.curve (ι j)) (range ∘ M.curve (ι l))
        ψ μ → IsTriangleIndex (range ∘ c i) (range ∘ c j) (range ∘ c l) ψ' μ) ∧
      ∀ z n, IsTriangleMultiplicity z ψ' n ↔ IsTriangleMultiplicity z ψ n := by
    intro x y v ψ
    induction ψ using Quot.ind with
    | mk u =>
      obtain ⟨u, hu⟩ := u
      have hu' := hu
      rw [← hT, ← hT, ← hT] at hu'
      have hiff := isTriangleIndex_perm_iff (hπ i) (hπ j) (hπ l) hu hu'
      exact ⟨_, fun μ => (hiff.1 μ).2, hiff.2⟩
  refine ⟨⟨hι.1.ne H.ne.1, hι.1.ne H.ne.2.1, hι.1.ne H.ne.2.2⟩, H.one,
    h.isDiscSetting_of_multi hπ _ H.fst, h.isDiscSetting_of_multi hπ _ H.snd,
    h.isDiscSetting_of_multi hπ _ H.top, ?_, ?_⟩
  · intro x hx y hy v hv ψ ψ' μ hμ hμ' hw hle q hq k hk
    obtain ⟨χ, h1, h2⟩ := key ψ
    obtain ⟨χ', h1', h2'⟩ := key ψ'
    exact (h2' q k).1 (H.triangles _ hx _ hy _ hv χ χ' μ (h1 μ hμ) (h1' μ hμ')
      (fun m k hk => (h2' _ k).2 (hw m k ((h2 _ k).1 hk)))
      (fun q hq he k k' hk hk' => hle q (hU ▸ hq) he k k' ((h2 q k).1 hk) ((h2' q k').1 hk'))
      q (hU ▸ hq) k ((h2 q k).2 hk))
  · intro hf μ x hx y hy v hv
    refine (H.finite hf μ _ hx _ hy _ hv).subset ?_
    rintro n ⟨ψ, hμ, hn, h0⟩
    obtain ⟨χ, h1, h2⟩ := key ψ
    exact ⟨χ, h1 μ hμ, (h2 _ n).2 hn, fun q hq k hk => h0 q (hU ▸ hq) k ((h2 q k).1 hk)⟩

section Maps

variable {Δ : MultiAnalyticData M} [Fact (1 ≤ (3 : ℝ≥0∞))] (hι : Surjective ι) {P Q R : M.PathOn}

/-- Discs that are regular for the circles in another order are regular. -/
theorem AreFamilies.hasRegularDiscs_of_reorderedData {hij : i ≠ j} (hij' : ι i ≠ ι j)
    (hP : (h.reorderedData hι hπ Δ).HasRegularDiscs 3 i j hij P) :
    Δ.HasRegularDiscs 3 (ι i) (ι j) hij' P := by
  have hT : ∀ i, torus (range ∘ c i) = torus (range ∘ M.curve (ι i)) := fun i =>
    torus_eq_of_perm (hπ i)
  refine fun hP' x y u hu hne => isRegularDisc_congr (hT i) (hT j)
    (hP hP' (h.reorderedPoint hπ i j x) (h.reorderedPoint hπ i j y) u ⟨?_, hu.2⟩ hne)
  show IsWhitneyDisk (torus (range ∘ c i)) (torus (range ∘ c j)) x.1 y.1 u
  rw [hT, hT]
  exact hu.1

/-- **Paths that are regular for the circles in another order** are regular. -/
theorem AreFamilies.isRegularPath_of_reorderedData {hij : i ≠ j} (hij' : ι i ≠ ι j)
    (hP : (h.reorderedData hι hπ Δ).IsRegularPath 3 i j hij P) :
    Δ.IsRegularPath 3 (ι i) (ι j) hij' P :=
  ⟨hP.path, h.hasRegularDiscs_of_reorderedData hπ hι hij' hP.regular,
    h.hasRegularDiscs_of_reorderedData hπ hι hij'.symm hP.regular_reverse⟩

/-- **The counts of triangles** of regular families are the same. -/
theorem AreFamilies.isTriangleCount_of_reorderedData (hij : i ≠ j) (hij' : ι i ≠ ι j) (hjl : j ≠ l)
    (hjl' : ι j ≠ ι l) {S₁ : Set (h.multi.Generator i j)}
    {S₂ : Set (h.multi.Generator j l)} {S₃ : Set (h.multi.Generator i l)}
    {c₀ : h.multi.Generator i j → h.multi.Generator j l → h.multi.Generator i l → ℤ → ZMod 2}
    (hc : IsTriangleCount (h.reorderedData hι hπ Δ) 3 m (trianglePaths (D := h.multi) i l P Q R)
      S₁ S₂ S₃ c₀) :
    IsTriangleCount Δ 3 m (trianglePaths (ι i) (ι l) P Q R) (h.reorderedPoint hπ i j ⁻¹' S₁)
      (h.reorderedPoint hπ j l ⁻¹' S₂) (h.reorderedPoint hπ i l ⁻¹' S₃) fun x y v =>
        c₀ (h.reorderedPoint hπ i j x) (h.reorderedPoint hπ j l y) (h.reorderedPoint hπ i l v) := by
  have hπ' : ∀ i k, range (M.curve (ι i) k) = range (c i ((π i).symm k)) := fun i k => by
    rw [hπ, Equiv.apply_symm_apply]
  intro b
  obtain ⟨K, hK, hKc⟩ := hc b
  refine ⟨K, ?_, fun x hx y hy v hv n hn => (h.triangles_reorderedPoint hπ m K x y v n).symm.trans
    (hKc _ hx _ hy _ hv n hn)⟩
  rw [MultiAnalyticData.IsRegularFamily, trianglePaths_fst _ _ _ hjl, trianglePaths_snd _ _ _ hij,
    trianglePaths_top] at hK
  rw [MultiAnalyticData.IsRegularFamily, trianglePaths_fst _ _ _ hjl', trianglePaths_snd _ _ _ hij',
    trianglePaths_top]
  exact ⟨hasRegularTriangles_of_perm (hπ' i) (hπ' j) (hπ' l) hK.1, hK.2.imp fun _ hT =>
    ⟨hT.1, isTriangleFamily_of_perm (hπ' i) (hπ' j) (hπ' l) hT.2⟩⟩

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- A top generator for the circles in another order is one. -/
theorem AreFamilies.isTopGenerator_of_multi {θ : h.multi.Generator i j × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    (hθ : IsTopGenerator (range ∘ h.multi.curve i) (range ∘ h.multi.curve j) (h.multi.w m) P θ) :
    IsTopGenerator (range ∘ M.curve (ι i)) (range ∘ M.curve (ι j)) (M.w m) P
      (relabel (ZMod 2) _ (h.reorderedPoint hπ i j).symm θ) := by
  have hπ' : ∀ i k, range (M.curve (ι i) k) = range (c i ((π i).symm k)) := fun i k => by
    rw [hπ, Equiv.apply_symm_apply]
  exact isTopGenerator_of_perm (hπ' i) (hπ' j) (h.reorderedPoint hπ i j).symm (fun _ => rfl) hθ

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- Products with a top generator, for equal coefficients. -/
theorem AreFamilies.levelMap_cornerSum (hij : i ≠ j) (hij' : ι i ≠ ι j)
    {θ : h.multi.Generator i j × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    (hθ : IsTopGenerator (range ∘ h.multi.curve i) (range ∘ h.multi.curve j) (h.multi.w m) P θ)
    {A A' B B' : Type*} (e : A ≃ A') (e' : B ≃ B') {c₀ : A → h.multi.Generator i j → B → ℤ → ZMod 2}
    {c' : A' → M.Generator (ι i) (ι j) → B' → ℤ → ZMod 2}
    (hc : ∀ x y v, c' (e x) ((h.reorderedPoint hπ i j).symm y) (e' v) = c₀ x y v) (L : Set ℤ) :
    levelMap (cornerSum (fun x (y : torsionGenerators M m (ι i) (ι j)) v => c' x y v)
        (torsionPart m (relabel (ZMod 2) _ (h.reorderedPoint hπ i j).symm θ))) L ∘ₗ
          relabel (ZMod 2) L e =
      relabel (ZMod 2) L e' ∘ₗ levelMap (cornerSum
        (fun x (y : torsionGenerators h.multi m i j) v => c₀ x y v)
          (torsionPart (D := h.multi) m θ)) L := by
  refine levelMap_comp_lmapDomain e e' (fun x v n => ?_) L
  have h₁ := cornerSum_ofBlock (c := c')
    (torsionPart m (relabel (ZMod 2) _ (h.reorderedPoint hπ i j).symm θ)) (e x) (e' v) n
  have h₂ := cornerSum_ofBlock (c := c₀) (torsionPart (D := h.multi) m θ) x v n
  rw [ofBlock_torsionPart hij' (h.isTopGenerator_of_multi hπ hθ)] at h₁
  rw [ofBlock_torsionPart hij hθ] at h₂
  exact h₁.symm.trans (((Finsupp.sum_mapDomain_index (fun _ => zero_mul _) fun _ _ _ =>
    add_mul _ _ _).trans (Finsupp.sum_congr fun y _ => congrArg (_ * ·)
      (congrFun (hc x y.1 v) _))).trans h₂)

section

variable (hij : i ≠ j) (hij' : ι i ≠ ι j) (hjl : j ≠ l) (hjl' : ι j ≠ ι l)
  {S₁ : Set (h.multi.Generator i j)} {S₂ : Set (h.multi.Generator j l)}
  {S₃ : Set (h.multi.Generator i l)} {S₁' : Set (M.Generator (ι i) (ι j))}
  {S₂' : Set (M.Generator (ι j) (ι l))} {S₃' : Set (M.Generator (ι i) (ι l))} (e₃ : S₃ ≃ S₃')
  (he₃ : ∀ v, h.reorderedPoint hπ i l (e₃ v) = v)

include hij hij' hjl hjl' he₃

/-- **Maps of changes of the upper circles** are the same. -/
theorem AreFamilies.exists_isUpperMap (e₁ : S₁ ≃ S₁')
    (he₁ : ∀ x, h.reorderedPoint hπ i j (e₁ x) = x)
    {φ : (S₁ × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S₃ × f.levels →₀ ZMod 2)}
    (hφ : IsUpperMap (h.reorderedData hι hπ Δ) m f hjl P R φ) :
    ∃ ψ, IsUpperMap Δ m f hjl' P R ψ ∧
      ψ ∘ₗ relabel (ZMod 2) f.levels e₁ = relabel (ZMod 2) f.levels e₃ ∘ₗ φ := by
  obtain ⟨Q, θ, c₀, hQ, hθ, hc, rfl⟩ := hφ
  have hc' := h.isTriangleCount_of_reorderedData hπ hι hij hij' hjl hjl' hc
  rw [h.preimage_torsionGenerators hπ, preimage_eq_of_equiv _ e₁ he₁,
    preimage_eq_of_equiv _ e₃ he₃] at hc'
  exact ⟨_, ⟨Q, _, _, h.isRegularPath_of_reorderedData hπ hι hjl' hQ,
    h.isTopGenerator_of_multi hπ hθ, hc', rfl⟩, h.levelMap_cornerSum hπ hjl hjl' hθ e₁ e₃
      (c₀ := fun x y v => c₀ x y v) (c' := fun x y v => c₀ (h.reorderedPoint hπ i j x)
        (h.reorderedPoint hπ j l y) (h.reorderedPoint hπ i l v)) (fun x y v => by
          rw [he₁, he₃, Equiv.apply_symm_apply]) _⟩

/-- **Maps of changes of the lower circles** are the same. -/
theorem AreFamilies.exists_isLowerMap (e₂ : S₂ ≃ S₂')
    (he₂ : ∀ y, h.reorderedPoint hπ j l (e₂ y) = y)
    {φ : (S₂ × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S₃ × f.levels →₀ ZMod 2)}
    (hφ : IsLowerMap (h.reorderedData hι hπ Δ) m f hij Q R φ) :
    ∃ ψ, IsLowerMap Δ m f hij' Q R ψ ∧
      ψ ∘ₗ relabel (ZMod 2) f.levels e₂ = relabel (ZMod 2) f.levels e₃ ∘ₗ φ := by
  obtain ⟨P, θ, c₀, hP, hθ, hc, rfl⟩ := hφ
  have hc' := h.isTriangleCount_of_reorderedData hπ hι hij hij' hjl hjl' hc
  rw [h.preimage_torsionGenerators hπ, preimage_eq_of_equiv _ e₂ he₂,
    preimage_eq_of_equiv _ e₃ he₃] at hc'
  exact ⟨_, ⟨P, _, _, h.isRegularPath_of_reorderedData hπ hι hij' hP,
    h.isTopGenerator_of_multi hπ hθ, hc', rfl⟩, h.levelMap_cornerSum hπ hij hij' hθ e₂ e₃
      (c₀ := fun y x v => c₀ x y v) (c' := fun y x v => c₀ (h.reorderedPoint hπ i j x)
        (h.reorderedPoint hπ j l y) (h.reorderedPoint hπ i l v)) (fun y x v => by
          rw [he₂, he₃, Equiv.apply_symm_apply]) _⟩

end

end Maps

end FurtherProofs.FloerNaturality
