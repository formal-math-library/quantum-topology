/-
Products of top generators near a long neck.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.NearbyMaps.Proofs.TorsionCorners
import Canon.Lemmas.FurtherProofs.FloerNaturality.OneHandles.Proofs.NeckMaps
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopMaps.Proofs.Composition

/-!
# Products of top generators near a long neck

Let the product of the top generators of two changes of circles be a top generator.  The changes of
the stabilised circles, one of which changes a circle of the torus to a thin translate and the other
one to a circle that crosses it once, have this property as well, in both orders: near a long neck
the triangles are those of the triple.

## Main results

* `FurtherProofs.FloerNaturality.isTopGenerator_chainsOn`: top generators under bijections.
* `FurtherProofs.NeckTriangles.IsNeckTriple.hasTopProduct`,
  `FurtherProofs.NeckTriangles.IsNeckTriple.hasTopProduct_turned`: the products.
-/

open Set Function Metric Filter HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FloerAnalysis.FlavourLevels FurtherTheory.FloerNaturality
open FurtherTheory.FloerNaturality.Associativity (discs triangles rightProduct)
open scoped NNReal ENNReal Real

noncomputable section

namespace FurtherProofs

open NeckTriangles

namespace FloerNaturality

/-- The highest class under a bijection of the generators that keeps the counts and the degrees. -/
theorem isTopCycle_chainsOn {R A A' : Type*} [CommRing R] {L : Set ℤ} {ι : A → A'}
    (hι : Bijective ι) {c : A → A → ℤ → R} {c' : A' → A' → ℤ → R}
    (h : ∀ x y n, c' (ι x) (ι y) n = c x y n) {M : A' → ℤ} {e : ℤ} {θ : A × L →₀ R}
    (hθ : IsTopCycle c (M ∘ ι) L e θ) : IsTopCycle c' M L e (chainsOn R L ι θ) := by
  have hd : ∀ v, levelDifferential c' L (chainsOn R L ι v) =
      chainsOn R L ι (levelDifferential c L v) := fun v =>
    LinearMap.congr_fun (levelMap_comp_chainsOn hι h) v
  have hinj : Injective (chainsOn R L ι) :=
    Finsupp.mapDomain_injective (hι.1.prodMap injective_id)
  have hsurj : Surjective (chainsOn R L ι) :=
    Finsupp.mapDomain_surjective (hι.2.prodMap surjective_id)
  have hr : ∀ {v}, chainsOn R L ι v ∈ LinearMap.range (levelDifferential c' L) ↔
      v ∈ LinearMap.range (levelDifferential c L) := fun {v} => by
    refine ⟨fun ⟨w, hw⟩ => ?_, fun ⟨w, hw⟩ => ⟨_, (hd w).trans (congrArg _ hw)⟩⟩
    obtain ⟨w, rfl⟩ := hsurj w
    exact ⟨w, hinj ((hd w).symm.trans hw)⟩
  have hdeg : ∀ {k v}, chainsOn R L ι v ∈ degreeChains R L M k →
      v ∈ degreeChains R L (M ∘ ι) k := fun {k v} hv => by
    have := partOn_mem_degreeChains hι.1 hv
    rwa [← LinearMap.comp_apply, partOn_comp_chainsOn] at this
  have h0 : ∀ {v}, levelDifferential c' L (chainsOn R L ι v) = 0 →
      levelDifferential c L v = 0 := fun {v} hv =>
    hinj ((hd v).symm.trans (hv.trans (map_zero _).symm))
  refine ⟨chainsOn_mem_degreeChains hθ.mem_degreeChains, ?_, fun hr' => hθ.notMem_range (hr.1 hr'),
    fun v hv hv0 => ?_, fun k hk v hv hv0 => ?_⟩
  · rw [hd, hθ.differential_eq_zero, map_zero]
  · obtain ⟨v, rfl⟩ := hsurj v
    obtain ⟨r, hr'⟩ := hθ.exists_sub_mem_range v (hdeg hv) (h0 hv0)
    exact ⟨r, by rw [← map_smul, ← map_sub, hr]; exact hr'⟩
  · obtain ⟨v, rfl⟩ := hsurj v
    exact hr.2 (hθ.mem_range_of_lt k hk v (hdeg hv) (h0 hv0))

section Bijection

variable {N N' : ℕ} {D : MultiDiagram N} {D' : MultiDiagram N'} {m : Fin D.k} {m' : Fin D'.k}
  {a b : Fin N} {a' b' : Fin N'} (hk : D.k = 1) (hk' : D'.k = 1) (hab : a ≠ b) (hab' : a' ≠ b')
  {ι : D.Generator a b → D'.Generator a' b'}
  (hdeg : ∀ x y d, (D'.pair a' b' hab').HasDegreeDifference (ι x) (ι y) d ↔
    (D.pair a b hab).HasDegreeDifference x y d)
include hk hk' hdeg

/-- Maps of generators that keep the relative degrees keep torsion. -/
theorem mem_torsionGenerators_iff_of_degree (x : D.Generator a b) :
    ι x ∈ torsionGenerators D' m' a' b' ↔ x ∈ torsionGenerators D m a b :=
  (isTorsionAt_iff_isTorsionGenerator (E := D'.pair a' b' hab') hk' m' _).symm.trans
    ((forall_congr' fun d => by rw [hdeg]).trans
      (isTorsionAt_iff_isTorsionGenerator (E := D.pair a b hab) hk m x))

/-- They keep the `Spin^c` structures. -/
theorem areInOneSpinClass_iff_of_degree (x y : D.Generator a b) :
    AreInOneSpinClass (range ∘ D'.curve a') (range ∘ D'.curve b') (D'.w m') (ι x) (ι y) ↔
      AreInOneSpinClass (range ∘ D.curve a) (range ∘ D.curve b) (D.w m) x y :=
  (areInOneSpinClass_iff_exists (E := D'.pair a' b' hab') hk' m').trans
    ((exists_congr fun d => hdeg x y d).trans
      (areInOneSpinClass_iff_exists (E := D.pair a b hab) hk m).symm)

/-- They keep the degrees of torsion generators when they are surjective. -/
theorem isTorsionDegree_of_degree (hι : Surjective ι) {M : D'.Generator a' b' → ℤ}
    (hM : IsTorsionDegree (range ∘ D.curve a) (range ∘ D.curve b) (D.w m) (M ∘ ι)) :
    IsTorsionDegree (range ∘ D'.curve a') (range ∘ D'.curve b') (D'.w m') M := by
  refine (isTorsionDegree_iff (E := D'.pair a' b' hab') hk' m').2 fun x y hx hy d hd => ?_
  obtain ⟨x, rfl⟩ := hι x
  obtain ⟨y, rfl⟩ := hι y
  exact (isTorsionDegree_iff (E := D.pair a b hab) hk m).1 hM x y (fun d hd => hx d ((hdeg x x d).2
    hd)) (fun d hd => hy d ((hdeg y y d).2 hd)) d ((hdeg x y d).1 hd)

/-- **Top generators go to top generators** along bijections of generators that keep the relative
degrees and the counts of discs. -/
theorem isTopGenerator_chainsOn (hι : Bijective ι) {P : D.PathOn} {P' : D'.PathOn}
    (h : ∀ x ∈ torsionGenerators D m a b, ∀ y ∈ torsionGenerators D m a b, ∀ n,
      discs m' P' (ι x) (ι y) n = discs m P x y n)
    {θ : D.Generator a b × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    (hθ : IsTopGenerator (range ∘ D.curve a) (range ∘ D.curve b) (D.w m) P θ) :
    IsTopGenerator (range ∘ D'.curve a') (range ∘ D'.curve b') (D'.w m') P'
      (chainsOn (ZMod 2) (Iic 0) ι θ) := by
  have htor := mem_torsionGenerators_iff_of_degree (m := m) (m' := m') hk hk' hab hab' hdeg
  obtain ⟨hspin, M, e, u, hM, hu, rfl⟩ := (isTopGenerator_iff (respectsBlock_discs hab
    (isClassClosed_torsionGenerators m hab) m P)).1 hθ
  obtain ⟨M, rfl⟩ : ∃ M' : D'.Generator a' b' → ℤ, M' ∘ ι = M :=
    ⟨M ∘ (Equiv.ofBijective ι hι).symm, funext fun x =>
      congrArg M ((Equiv.ofBijective ι hι).symm_apply_apply x)⟩
  refine (isTopGenerator_iff (respectsBlock_discs hab' (isClassClosed_torsionGenerators m' hab') m'
    P')).2 ⟨hι.2.forall₂.2 fun x y hx hy => (areInOneSpinClass_iff_of_degree hk hk' hab hab' hdeg x
      y).2 (hspin x y ((htor x).1 hx) ((htor y).1 hy)), M, e,
      chainsOn (ZMod 2) (Iic 0) (fun x => ⟨ι x.1, (htor x.1).2 x.2⟩ :
        torsionGenerators D m a b → torsionGenerators D' m' a' b') u,
      isTorsionDegree_of_degree hk hk' hab hab' hdeg hι.2 hM, ?_, ?_⟩
  · refine isTopCycle_chainsOn ⟨fun x y hxy => Subtype.ext (hι.1 (Subtype.mk_eq_mk.1 hxy)),
      fun x => ?_⟩ (fun x y n => h x.1 x.2 y.1 y.2 n) hu
    obtain ⟨y, hy⟩ := hι.2 x.1
    exact ⟨⟨y, (htor y).1 (hy ▸ x.2)⟩, Subtype.ext hy⟩
  · show Finsupp.mapDomain _ (Finsupp.mapDomain _ u) = Finsupp.mapDomain _ (Finsupp.mapDomain _ u)
    rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
    rfl

end Bijection

/-- **Families with given counts.**  When the triangles between the generators have finitely many
multiplicities, some regular family has all the counts. -/
theorem exists_isRegularFamily_of_isTriangleCount {N : ℕ} {D : MultiDiagram N} {m : Fin D.k}
    {i j l : Fin N} {Δ : MultiAnalyticData D} [Fact (1 ≤ (3 : ℝ≥0∞))] {f₁ f₂ f : Flavour}
    {S₁ : Set (D.Generator i j)} {S₂ : Set (D.Generator j l)} {S₃ : Set (D.Generator i l)}
    (H : IsProductSetting D m f₁ f₂ f S₁ S₂ S₃) (hf : (-1 : ℤ) ∈ f.levels)
    {J : Fin N → Fin N → D.PathOn}
    {c : D.Generator i j → D.Generator j l → D.Generator i l → ℤ → ZMod 2}
    (hc : IsTriangleCount Δ 3 m J S₁ S₂ S₃ c) : ∃ K, Δ.IsRegularFamily 3 J i j l K ∧
      ∀ x ∈ S₁, ∀ y ∈ S₂, ∀ v ∈ S₃, ∀ n, triangles m K x y v n = c x y v n := by
  have := (D.pair i j H.ne.1).finite_generator
  have := (D.pair j l H.ne.2.1).finite_generator
  have := (D.pair i l H.ne.2.2).finite_generator
  obtain ⟨b, hb⟩ := (finite_iUnion fun q : S₁ × S₂ × S₃ =>
    H.finite hf 0 q.1 q.1.2 q.2.1 q.2.1.2 q.2.2 q.2.2.2).bddAbove
  have h0 : ∀ {K}, Δ.IsRegularFamily 3 J i j l K → ∀ x ∈ S₁, ∀ y ∈ S₂, ∀ v ∈ S₃, ∀ n,
      (b.toNat : ℤ) < n → triangles m K x y v n = 0 := fun {K} hK x hx y hy v hv n hn => by
    by_contra hne
    obtain ⟨-, T, -, hT⟩ := hK
    have := hb (mem_iUnion.2
      ⟨(⟨x, hx⟩, ⟨y, hy⟩, ⟨v, hv⟩), exists_class_of_triangles_ne_zero hT hne⟩)
    omega
  obtain ⟨K, hK, he⟩ := hc b.toNat
  refine ⟨K, hK, fun x hx y hy v hv n => ?_⟩
  by_cases hn : n ≤ b.toNat
  · exact he x hx y hy v hv n hn
  · obtain ⟨K', hK', he'⟩ := hc n.toNat
    rw [h0 hK x hx y hy v hv n (not_le.1 hn), ← he' x hx y hy v hv n (Int.self_le_toNat n),
      h0 hK' x hx y hy v hv n (not_le.1 hn)]

variable {D : MultiDiagram 3} {c : BoundaryCoordinates D.Surface 1}
  {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)} {T : MarkedCircles}
  {i j l : Fin 3} {m : Fin D.k}

section Pair

variable {b : ℕ → ℕ} (hold : T.HasOldDiscs b) (hk : D.k = 1) (hij : i < j) {τ : AngleTorus → ℤ}
  (hτ : T.IsCrossingDegree i j τ) {p : AngleTorus}
  (hp : p ∈ range (T.circle i) ∩ range (T.circle j))
  (hall : ∀ r ∈ range (T.circle i) ∩ range (T.circle j), r = p) {J : D.PathOn}
  {P : (modelMultiDiagram D c hc hdis T.isTorusSystem).PathOn}
  (H : HasCountsAbove hc hdis T m (torsionGenerators D m i j) J P)

include hold hk hij hτ

/-- The relative degrees of the generators of the families in the other order over one crossing. -/
theorem hasDegreeDifference_overGenerator_symm_iff (x y : D.Generator j i) (d : ℤ) :
    ((modelMultiDiagram D c hc hdis T.isTorusSystem).pair j i hij.ne').HasDegreeDifference
      (overGenerator hc hdis T.isTorusSystem x hp.symm)
      (overGenerator hc hdis T.isTorusSystem y hp.symm) d ↔
        (D.pair j i hij.ne').HasDegreeDifference x y d := by
  have e := hasDegreeDifference_overGenerator_iff hc hdis hold hk hij hp hp hτ
    (x := swapGenerator y) (y := swapGenerator x) (d := d)
  rw [sub_self, sub_zero] at e
  exact (Duality.hasDegreeDifference_dual_iff ((modelMultiDiagram D c hc hdis
    T.isTorusSystem).pair i j hij.ne) _ _ d).trans
      (e.trans (Duality.hasDegreeDifference_dual_iff (D.pair i j hij.ne) x y d).symm)

include hall H

/-- **The top generator over that of a pair** when the circles of the torus cross once. -/
theorem HasCountsAbove.isTopGenerator_of_eq {θ : D.Generator i j × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    (hθ : IsTopGenerator (range ∘ D.curve i) (range ∘ D.curve j) (D.w m) J θ) :
    IsTopGenerator (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
      (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j)
      ((modelMultiDiagram D c hc hdis T.isTorusSystem).w m) P
      (chainsOn (ZMod 2) (Iic 0) (fun x => overGenerator hc hdis T.isTorusSystem x hp) θ) :=
  isTopGenerator_chainsOn (D' := modelMultiDiagram D c hc hdis T.isTorusSystem) hk hk hij.ne hij.ne
    (fun x y d => by
      rw [hasDegreeDifference_overGenerator_iff hc hdis hold hk hij hp hp hτ, sub_self, sub_zero])
    (bijective_overGenerator hp hall)
    (fun x hx y hy n => (H x hx y hy p p hp hp (by rw [hτ.discIndex_eq, sub_self]) n).1 rfl) hθ

/-- So it is for the families in the other order and the reversed paths. -/
theorem HasCountsAbove.isTopGenerator_reverse {θ : D.Generator j i × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    (hθ : IsTopGenerator (range ∘ D.curve j) (range ∘ D.curve i) (D.w m) (fun s => J (1 - s)) θ) :
    IsTopGenerator (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j)
      (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
      ((modelMultiDiagram D c hc hdis T.isTorusSystem).w m) (fun s => P (1 - s))
      (chainsOn (ZMod 2) (Iic 0) (fun x => overGenerator hc hdis T.isTorusSystem x hp.symm) θ) :=
  isTopGenerator_chainsOn (D' := modelMultiDiagram D c hc hdis T.isTorusSystem) hk hk hij.ne'
    hij.ne' (hasDegreeDifference_overGenerator_symm_iff hold hk hij hτ hp)
    (bijective_overGenerator hp.symm fun r hr => hall r hr.symm) (fun x hx y hy n =>
      (discs_reverse (D := modelMultiDiagram D c hc hdis T.isTorusSystem) hij.ne P
      (overGenerator hc hdis T.isTorusSystem (swapGenerator y) hp)
      (overGenerator hc hdis T.isTorusSystem (swapGenerator x) hp) n).trans
        (((H _ ((swapGenerator_mem_torsionGenerators_iff m hij.ne').2 hy) _
          ((swapGenerator_mem_torsionGenerators_iff m hij.ne').2 hx) p p hp hp
            (by rw [hτ.discIndex_eq, sub_self]) n).1 rfl).trans
              (discs_reverse hij.ne J _ _ n).symm)) hθ

end Pair

variable [Fact (1 ≤ (3 : ℝ≥0∞))]
  {Δ' : MultiAnalyticData (modelMultiDiagram D c hc hdis T.isTorusSystem)}

/-- **Products of top generators over others**, with the triangles of another product. -/
theorem hasTopProduct_of_triangles (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) {p q r : AngleTorus}
    (hp : p ∈ range (T.circle i) ∩ range (T.circle j))
    (hq : q ∈ range (T.circle j) ∩ range (T.circle l))
    (hr : r ∈ range (T.circle i) ∩ range (T.circle l))
    (hall : ∀ s ∈ range (T.circle i) ∩ range (T.circle l), s = r) {K : D.FamilyOn}
    {P Q R : (modelMultiDiagram D c hc hdis T.isTorusSystem).PathOn}
    {L : (modelMultiDiagram D c hc hdis T.isTorusSystem).FamilyOn}
    (hP : Δ'.IsRegularPath 3 i j hij P) (hQ : Δ'.IsRegularPath 3 j l hjl Q)
    (hR : Δ'.IsRegularPath 3 i l hil R)
    (hL : Δ'.IsRegularFamily 3 (trianglePaths i l P Q R) i j l L)
    (hKL : ∀ x ∈ torsionGenerators D m i j, ∀ y ∈ torsionGenerators D m j l,
      ∀ v ∈ torsionGenerators D m i l, ∀ n,
        triangles (D := modelMultiDiagram D c hc hdis T.isTorusSystem) m L
          (overGenerator hc hdis T.isTorusSystem x hp) (overGenerator hc hdis T.isTorusSystem y hq)
          (overGenerator hc hdis T.isTorusSystem v hr) n = triangles m K x y v n)
    (hclass : ∀ {x y v}, (modelMultiDiagram D c hc hdis T.isTorusSystem).TriClass
      (overGenerator hc hdis T.isTorusSystem x hp) (overGenerator hc hdis T.isTorusSystem y hq)
      (overGenerator hc hdis T.isTorusSystem v hr) → Nonempty (D.TriClass x y v))
    (htors : ∀ x ∈ torsionGenerators D m i j, ∀ y ∈ torsionGenerators D m j l, ∀ v,
      Nonempty (D.TriClass x y v) → v ∈ torsionGenerators D m i l)
    {t : D.Generator i j × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    {u : D.Generator j l × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    (ht' : ∀ x ∈ t.support, x.1 ∈ torsionGenerators D m i j)
    (hu' : ∀ y ∈ u.support, y.1 ∈ torsionGenerators D m j l)
    (ht : IsTopGenerator (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
      (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j)
      ((modelMultiDiagram D c hc hdis T.isTorusSystem).w m) P
      (chainsOn (ZMod 2) (Iic 0) (fun x => overGenerator hc hdis T.isTorusSystem x hp) t))
    (hu : IsTopGenerator (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j)
      (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve l)
      ((modelMultiDiagram D c hc hdis T.isTorusSystem).w m) Q
      (chainsOn (ZMod 2) (Iic 0) (fun x => overGenerator hc hdis T.isTorusSystem x hq) u))
    (hv : IsTopGenerator (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
      (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve l)
      ((modelMultiDiagram D c hc hdis T.isTorusSystem).w m) R
      (chainsOn (ZMod 2) (Iic 0) (fun x => overGenerator hc hdis T.isTorusSystem x hr)
        (levelMap (rightProduct m K u) (Iic 0) t))) :
    HasTopProduct Δ' m hij hjl hil := by
  refine ⟨P, Q, R, L, _, _, hP, hQ, hR, hL, ht, hu, ?_⟩
  rw [← levelMap_cornerSum_chainsOn (c := triangles m K)
    (c' := triangles (D := modelMultiDiagram D c hc hdis T.isTorusSystem) m L)
    (bijective_overGenerator hr hall) fun x hx y hy v n => ?_] at hv
  · exact hv
  · by_cases hv' : v ∈ torsionGenerators D m i l
    · exact hKL x.1 (ht' x hx) y.1 (hu' y hy) v hv' n
    · have h0 := fun ψ => hv' (htors x.1 (ht' x hx) y.1 (hu' y hy) v ψ)
      refine Eq.trans ?_ (Eq.symm ?_) (b := 0) <;> by_contra hne <;>
        obtain ⟨ψ, -⟩ := MinusTriangle.exists_class_of_triangleLevelCount_ne_zero hne
      exacts [h0 (hclass ψ), h0 ⟨ψ⟩]

end FloerNaturality

namespace NeckTriangles

open FloerNaturality

variable {D : MultiDiagram 3} {Δ : MultiAnalyticData D} {J : Fin 3 → Fin 3 → D.PathOn}
  {K : D.FamilyOn} {m : Fin D.k} {T : MarkedCircles} {c : BoundaryCoordinates D.Surface 1}
  {S : TripleSetup Δ J K (torsionGenerators D m) T} {B : ℝ} {C : ℝ≥0}
  {O : Set (SymmetricProductSpace D.Surface D.d)} {ρ t : ℝ} {χ : AngleTorus → ℝ}
  {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)} {β : ℂ → ℝ}
  {Δ' : MultiAnalyticData (modelMultiDiagram D c hc hdis T.isTorusSystem)}
  {J' : Fin 3 → Fin 3 → (modelMultiDiagram D c hc hdis T.isTorusSystem).PathOn}
  {K' : (modelMultiDiagram D c hc hdis T.isTorusSystem).FamilyOn}
  {Θ : OpenPartialHomeomorph (SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1))
    (SymmetricProductSpace (ModelSurface c) (D.d + 1))}

/-- Classes of triangles of the model come from the triple. -/
theorem MarkedCircles.HasOldTriangles.nonempty_triClass {b : ℕ → ℕ} (hold : T.HasOldTriangles b)
    (hk : D.k = 1) {x : D.Generator 0 1} {y : D.Generator 1 2} {v : D.Generator 0 2}
    {p q r : AngleTorus} {hp : p ∈ range (T.circle 0) ∩ range (T.circle 1)}
    {hq : q ∈ range (T.circle 1) ∩ range (T.circle 2)}
    {hr : r ∈ range (T.circle 0) ∩ range (T.circle 2)}
    (ψ : (modelMultiDiagram D c hc hdis T.isTorusSystem).TriClass
      (overGenerator hc hdis T.isTorusSystem x hp) (overGenerator hc hdis T.isTorusSystem y hq)
      (overGenerator hc hdis T.isTorusSystem v hr)) : Nonempty (D.TriClass x y v) := by
  let M := modelMultiDiagram D c hc hdis T.isTorusSystem
  obtain ⟨g, hg⟩ := HS.exists_isTriangleMultiplicities ψ
  obtain ⟨μ, hμ, -⟩ := Polygon.existsUnique_isTriangleIndex (M.isCurveFamily_curve 0)
    (M.isCurveFamily_curve 1) (M.isCurveFamily_curve 2) (M.pair 0 1 (by decide)).crosses
    (M.pair 1 2 (by decide)).crosses (M.pair 0 2 (by decide)).crosses ψ
  obtain ⟨φ, -⟩ := hold hk hc hdis rfl rfl rfl ψ hg hμ
  exact ⟨φ⟩

variable (h : IsNeckTriple S B C O ρ t χ c hc hdis β Δ' J' K' Θ)
  (hs : HasSplitTriangles S hc hdis K' Θ) (hd : HasSplitDiscs S hc hdis J' Θ)
  (hT : T.IsThinTriple) (hk : D.k = 1) (hρ : ρ < 2 * T.radius) {N : ℕ}
  (hN : HasLowTriangleBound D (torsionGenerators D m) N)
  (hN' : ∀ i j (hij : i < j), HasLowDomainBound (D.pair i j hij.ne) (torsionGenerators D m i j) N)
  [Fact (1 ≤ (3 : ℝ≥0∞))] {θ : D.Generator 0 1 × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
  (hθ : IsTopGenerator (range ∘ D.curve 0) (range ∘ D.curve 1) (D.w m) (J 0 1) θ)
  {q r : AngleTorus} (hq : q ∈ range (T.circle 1) ∩ range (T.circle 2))
  (hr : r ∈ range (T.circle 0) ∩ range (T.circle 2))

include h hs hd hT hk hρ hN hN' hθ

/-- **A regular family near a long neck** with the discs and triangles of the triple. -/
theorem IsNeckTriple.exists_isRegularFamily
    (hset : IsDiscSetting ((modelMultiDiagram D c hc hdis T.isTorusSystem).pair 0 1 (by decide))
      .minus (torsionGenerators (modelMultiDiagram D c hc hdis T.isTorusSystem) m 0 1)) :
    ∃ P₀ P₁ P₂ L, Δ'.IsRegularPath 3 0 1 (by decide) P₀ ∧
      Δ'.IsRegularPath 3 1 2 (by decide) P₁ ∧ Δ'.IsRegularPath 3 0 2 (by decide) P₂ ∧
        HasCountsAbove hc hdis T m (torsionGenerators D m 1 2) (J 1 2) P₁ ∧
        HasCountsAbove hc hdis T m (torsionGenerators D m 0 2) (J 0 2) P₂ ∧
        IsTopGenerator (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve 0)
          (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve 1)
          ((modelMultiDiagram D c hc hdis T.isTorusSystem).w m) P₀ (chainsOn (ZMod 2) (Iic 0)
            (fun x => overGenerator hc hdis T.isTorusSystem x hT.crossing_mem) θ) ∧
        Δ'.IsRegularFamily 3 (trianglePaths 0 2 P₀ P₁ P₂) 0 1 2 L ∧
        ∀ x ∈ torsionGenerators D m 0 1, ∀ y ∈ torsionGenerators D m 1 2,
          ∀ v ∈ torsionGenerators D m 0 2, ∀ n,
            triangles (D := modelMultiDiagram D c hc hdis T.isTorusSystem) m L
              (overGenerator hc hdis T.isTorusSystem x hT.crossing_mem)
              (overGenerator hc hdis T.isTorusSystem y hq)
              (overGenerator hc hdis T.isTorusSystem v hr) n = triangles m K x y v n := by
  have hV := fun i j (hij : i < j) x (hx : x ∈ torsionGenerators D m i j) y hxy =>
    (isClassClosed_torsionGenerators m hij.ne x y hxy).1 hx
  have hcount := fun i j (hij : i < j) => eventually_hasCountsAbove h hd hT.hasSimpleDiscs
    hT.hasOldDiscs hk hρ.le hij hN' (hT.neg_one_le_discIndex i j) (hV i j hij) m
  obtain ⟨A, hA, E, hE, hAE⟩ := eventually_prod_iff.1
    (h.eventually_exists_isRegularFamily hs hd hT hk hρ hN hN' hV rfl hθ hq hr hset)
  obtain ⟨P₁, hP₁, hA₁, h₁⟩ := ((frequently_isRegularPath Δ' (by decide)
    (h.path 1 2 (by decide))).and_eventually (hA.and (hcount 1 2 (by decide)))).exists
  obtain ⟨P₂, hP₂, hE₂, h₂⟩ := ((frequently_isRegularPath Δ' (by decide)
    (h.path 0 2 (by decide))).and_eventually (hE.and (hcount 0 2 (by decide)))).exists
  obtain ⟨P₀, L, h₀, htop, hL, hKL⟩ := hAE hA₁ hE₂ hP₁ hP₂
  exact ⟨P₀, P₁, P₂, L, h₀, hP₁, hP₂, h₁, h₂, htop, hL, hKL⟩

omit hq hr in
/-- **A thin pair before a dual one**: when the triangles of a triple take top generators to a top
generator, so do those of the model. -/
theorem IsNeckTriple.hasTopProduct
    (hset : IsDiscSetting ((modelMultiDiagram D c hc hdis T.isTorusSystem).pair 0 1 (by decide))
      .minus (torsionGenerators (modelMultiDiagram D c hc hdis T.isTorusSystem) m 0 1))
    (htors : ∀ x ∈ torsionGenerators D m 0 1, ∀ y ∈ torsionGenerators D m 1 2, ∀ v,
      Nonempty (D.TriClass x y v) → v ∈ torsionGenerators D m 0 2)
    {u : D.Generator 1 2 × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    (hu : IsTopGenerator (range ∘ D.curve 1) (range ∘ D.curve 2) (D.w m) (J 1 2) u)
    (hv : IsTopGenerator (range ∘ D.curve 0) (range ∘ D.curve 2) (D.w m) (J 0 2)
      (levelMap (rightProduct m K u) (Iic 0) θ)) :
    HasTopProduct Δ' m (i := 0) (j := 1) (l := 2) (by decide) (by decide) (by decide) := by
  obtain ⟨q, hq, hq'⟩ := hT.exists_crossing (i := 1) (by decide)
  obtain ⟨r, hr, hr'⟩ := hT.exists_crossing (i := 0) (by decide)
  obtain ⟨P₀, P₁, P₂, L, h₀, hP₁, hP₂, h₁, h₂, htop, hL, hKL⟩ :=
    h.exists_isRegularFamily hs hd hT hk hρ hN hN' hθ hq hr hset
  obtain ⟨τ₁, hτ₁⟩ := hT.exists_isCrossingDegree_of_lt (i := 1) (j := 2) (by decide)
  obtain ⟨τ₂, hτ₂⟩ := hT.exists_isCrossingDegree_of_lt (i := 0) (j := 2) (by decide)
  exact hasTopProduct_of_triangles _ _ _ hT.crossing_mem hq hr hr' h₀ hP₁ hP₂ hL hKL
    (MarkedCircles.HasOldTriangles.nonempty_triClass hT.hasOldTriangles hk) htors
    (mem_torsionGenerators_of_isTopGenerator hθ) (mem_torsionGenerators_of_isTopGenerator hu) htop
    (h₁.isTopGenerator_of_eq hT.hasOldDiscs hk (by decide) hτ₁ hq hq' hu)
    (h₂.isTopGenerator_of_eq hT.hasOldDiscs hk (by decide) hτ₂ hr hr' hv)

omit hq hr in
/-- **A dual pair before a thin one**: the same in the cyclic order. -/
theorem IsNeckTriple.hasTopProduct_turned
    (H : IsProductSetting D m .minus .minus .minus (torsionGenerators D m 2 0)
      (torsionGenerators D m 0 1) (torsionGenerators D m 2 1))
    (H' : IsProductSetting (modelMultiDiagram D c hc hdis T.isTorusSystem) m .minus .minus .minus
      (torsionGenerators (modelMultiDiagram D c hc hdis T.isTorusSystem) m 2 0)
      (torsionGenerators (modelMultiDiagram D c hc hdis T.isTorusSystem) m 0 1)
      (torsionGenerators (modelMultiDiagram D c hc hdis T.isTorusSystem) m 2 1))
    (htors : ∀ x ∈ torsionGenerators D m 2 0, ∀ y ∈ torsionGenerators D m 0 1, ∀ v,
      Nonempty (D.TriClass x y v) → v ∈ torsionGenerators D m 2 1)
    {u : D.Generator 2 0 × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    (hu : IsTopGenerator (range ∘ D.curve 2) (range ∘ D.curve 0) (D.w m) (fun s => J 0 2 (1 - s)) u)
    (hv : ∀ L, Δ.IsRegularFamily 3 (trianglePaths 2 1 (fun s => J 0 2 (1 - s)) (J 0 1)
      fun s => J 1 2 (1 - s)) 2 0 1 L → IsTopGenerator (range ∘ D.curve 2) (range ∘ D.curve 1)
        (D.w m) (fun s => J 1 2 (1 - s)) (levelMap (rightProduct m L θ) (Iic 0) u)) :
    HasTopProduct Δ' m H.ne.1 H.ne.2.1 H.ne.2.2 := by
  obtain ⟨q, hq, hq'⟩ := hT.exists_crossing (i := 1) (by decide)
  obtain ⟨r, hr, hr'⟩ := hT.exists_crossing (i := 0) (by decide)
  obtain ⟨P₀, P₁, P₂, L, h₀, hP₁, hP₂, h₁, h₂, htop, hL, hKL⟩ :=
    h.exists_isRegularFamily hs hd hT hk hρ hN hN' hθ hq hr H'.snd
  obtain ⟨τ₁, hτ₁⟩ := hT.exists_isCrossingDegree_of_lt (i := 1) (j := 2) (by decide)
  obtain ⟨τ₂, hτ₂⟩ := hT.exists_isCrossingDegree_of_lt (i := 0) (j := 2) (by decide)
  obtain ⟨K₁, hK₁, e₁⟩ := exists_isRegularFamily_of_isTriangleCount H (by simp [Flavour.minus])
    (isTriangleCount_turned H (S.regular_path 0 1 (by decide)) (S.regular_path 1 2 (by decide))
      (S.regular_path 0 2 (by decide)) S.regular_family)
  obtain ⟨L₁, hL₁, e₂⟩ := exists_isRegularFamily_of_isTriangleCount H' (by simp [Flavour.minus])
    (isTriangleCount_turned H' (J := trianglePaths 0 2 P₀ P₁ P₂) h₀ hP₁ hP₂ hL)
  have hm := fun {a b} (hab : a ≠ b) (x : D.Generator a b) =>
    (swapGenerator_mem_torsionGenerators_iff m hab (x := x)).2
  have hm' := fun {a b : Fin 3} (hab : a < b) {p : AngleTorus}
      (hp : p ∈ range (T.circle a) ∩ range (T.circle b)) (x : D.Generator b a)
      (hx : x ∈ torsionGenerators D m b a) =>
    (swapGenerator_mem_torsionGenerators_iff (D := modelMultiDiagram D c hc hdis T.isTorusSystem) m
      hab.ne (x := overGenerator hc hdis T.isTorusSystem (swapGenerator x) hp)).2
        ((areAbove_torsionGenerators hT.hasOldDiscs hk hab
          (hT.exists_isCrossingDegree_of_lt hab).choose_spec _ _ _).2 (hm hab.ne' x hx))
  refine hasTopProduct_of_triangles _ _ _ hr.symm hT.crossing_mem hq.symm
    (fun s hs => hq' s hs.symm) (isRegularPath_reverse hP₂) h₀ (isRegularPath_reverse hP₁) hL₁
    (fun x hx y hy v hv n => ?_) (fun {x y v} ψ => ?_) htors
    (mem_torsionGenerators_of_isTopGenerator hu) (mem_torsionGenerators_of_isTopGenerator hθ)
    (h₂.isTopGenerator_reverse hT.hasOldDiscs hk (by decide) hτ₂ hr hr' hu) htop
    (h₁.isTopGenerator_reverse hT.hasOldDiscs hk (by decide) hτ₁ hq hq' (hv K₁ hK₁))
  · rw [e₁ x hx y hy v hv, ← hKL y hy _ (hm (by decide) v hv) _ (hm (by decide) x hx)]
    exact e₂ _ (hm' (by decide) hr x hx) _ ((areAbove_torsionGenerators hT.hasOldDiscs hk
      (by decide) hT.exists_isCrossingDegree.choose_spec.1 _ _ _).2 hy) _
        (hm' (by decide) hq v hv) n
  · exact (MarkedCircles.HasOldTriangles.nonempty_triClass hT.hasOldTriangles hk (x := y)
      (y := swapGenerator v) (v := swapGenerator x) (hp := hT.crossing_mem) (hq := hq) (hr := hr)
        (rotateClass (rotateClass ψ))).map rotateClass

end NeckTriangles

end FurtherProofs

end
