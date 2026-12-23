import Canon.Lemmas.FloerAnalysis.HS.TriangleLevel
import Canon.Lemmas.FloerAnalysis.SURG.TriangleAdmissible
import Canon.Lemmas.FloerAnalysis.SURG.TriangleParity
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SURG.Proofs.TriangleTheorem

/-!
# Models of the surgery triangle

For small widths the quadruples of a frame are admissible and the weighted far points filter
them.  So they are models of the surgery triangle as soon as the tops are cycles, each generator
has one small triangle to its copy, which avoids the weighted points, and the triangles at the
tops form lists of even length, all counted oddly near the complex structure.

## Main definitions

* `FurtherProofs.DInvariant.FloerAnalysis.Surgery.IsSmallTriangle`: one triangle, which avoids
  given points.
* `FurtherProofs.DInvariant.FloerAnalysis.Surgery.HasEvenTriangles`: an even list of triangles.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.Surgery.hasTriangleModels_of_parts`: the models.
-/

open Set Filter HeegaardFloer Manifold3

open scoped Manifold ContDiff TensorProduct Topology

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis.Surgery

open _root_.FloerAnalysis _root_.FloerAnalysis.Surgery

open FurtherProofs.DInvariant

variable {N : ℕ} {M : MultiDiagram N}

/-- One domain is the list of the domains at `x`, `y`, `v`; some class vanishes on its test set,
which holds the points `z`, and the triangles there are counted oddly. -/
def IsSmallTriangle (Δ : MultiAnalyticData M) (i j l : Fin N)
    (x y v : SymmetricProductSpace M.Surface M.d) (z : Finset M.Surface) : Prop :=
  ∃ (D : Set M.Surface) (f : M.Surface → ℤ),
    HasDomainList M i j l x y v (fun _ : Unit => D) (fun _ => f) ∧ ↑z ⊆ D ∧
    (∃ ψ : TriangleClass (torus (range ∘ M.curve i)) (torus (range ∘ M.curve j))
      (torus (range ∘ M.curve l)) x y v, ∀ p ∈ D, IsTriangleMultiplicity p ψ 0) ∧
    HasOddCountAt Δ i j l x y v D

/-- The domains at `x`, `y`, `v` form a list of even length, each counted oddly; the list may be
empty. -/
def HasEvenTriangles (Δ : MultiAnalyticData M) (i j l : Fin N)
    (x y v : SymmetricProductSpace M.Surface M.d) : Prop :=
  ∃ (n : ℕ) (D : Fin n → Set M.Surface) (f : Fin n → M.Surface → ℤ), Even n ∧
    HasDomainList M i j l x y v D f ∧ ∀ k, HasOddCountAt Δ i j l x y v (D k)

/-- A small triangle leaves compatible levels unchanged. -/
theorem IsSmallTriangle.level_eq {Δ : MultiAnalyticData M} {i j l : Fin N} (hij : i < j)
    (hjl : j < l) {x : M.Generator i j} {y : M.Generator j l} {v : M.Generator i l}
    {z : Finset M.Surface} (h : IsSmallTriangle Δ i j l x.1 y.1 v.1 z)
    {A : ∀ i j, M.Generator i j → ℚ} (hA : M.IsLevelSystem z A) :
    A i l v = A i j x + A j l y := by
  obtain ⟨D, f, hlist, hzD, ⟨ψ, hψ⟩, -⟩ := h
  refine HS.level_eq_of_avoids hij hjl ψ (fun m n => ?_) (fun p hp => hψ p (hzD hp))
    (Finset.Subset.refl z) hA
  have hm : M.w m ∈ D := hlist.w_mem () ⟨m, rfl⟩
  refine ⟨fun hn => ?_, fun hn => hn ▸ hψ _ hm⟩
  refine (existsUnique_isTriangleMultiplicity (fun c hc => ?_) (fun c hc => ?_)
    (fun c hc => ?_) ψ).unique hn (hψ _ hm)
  all_goals exact M.w_notMem m _ (mem_iUnion.2 ⟨c, hc⟩)

/-- **One family for small triangles.**  For paths near the complex structure every generic set
holds a family with a coefficient one at each of the given triples. -/
theorem exists_nhds_forall_small (Δ : MultiAnalyticData M) {i j l : Fin N} {ι : Type*} [Finite ι]
    (x : ι → M.Generator i j) (y : M.Generator j l) (v : ι → M.Generator i l)
    {z : Finset M.Surface} (h : ∀ a, IsSmallTriangle Δ i j l (x a).1 y.1 (v a).1 z)
    [Finite (M.Generator i l)] :
    ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace M.Surface M.d)),
      ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O,
        IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J₁ →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J₂ →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J₃ →
        ∀ P, HoldsForGenericTriangleFamily (range ∘ M.curve i) (range ∘ M.curve j)
            (range ∘ M.curve l) Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ P →
          ∃ L, P L ∧ ∀ a, triangleMap (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve l)
            M.w L (Finsupp.single (x a) 1 ⊗ₜ Finsupp.single y 1) (v a) = 1 := by
  choose D f hlist _ _ hodd using h
  obtain ⟨O, hO, hcount⟩ := exists_nhds_forall_parity Δ (fun a => (x a).1) (fun _ => y.1)
    (fun a => (v a).1) hlist fun a _ => hodd a
  refine ⟨O, hO, fun J₁ h₁ J₂ h₂ J₃ h₃ p₁ p₂ p₃ P hP => ?_⟩
  obtain ⟨L, hL, hpar⟩ := hcount J₁ h₁ J₂ h₂ J₃ h₃ p₁ p₂ p₃ P hP
  refine ⟨L, hL, fun a => ?_⟩
  rw [triangleMap_single_tmul_single_apply, hpar a]
  simp

/-- **One family for the tops.**  For paths near the complex structure every generic set holds a
family whose map sends two generators with even lists to zero. -/
theorem exists_nhds_forall_even (Δ : MultiAnalyticData M) {i j l : Fin N}
    (x : M.Generator i j) (y : M.Generator j l) [Finite (M.Generator i l)]
    (h : ∀ v : M.Generator i l, HasEvenTriangles Δ i j l x.1 y.1 v.1) :
    ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace M.Surface M.d)),
      ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O,
        IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J₁ →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J₂ →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J₃ →
        ∀ P, HoldsForGenericTriangleFamily (range ∘ M.curve i) (range ∘ M.curve j)
            (range ∘ M.curve l) Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ P →
          ∃ L, P L ∧ triangleMap (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve l)
            M.w L (Finsupp.single x 1 ⊗ₜ Finsupp.single y 1) = 0 := by
  choose n D f heven hlist hodd using h
  obtain ⟨O, hO, hcount⟩ := exists_nhds_forall_parity Δ (fun _ => x.1) (fun _ => y.1)
    (fun v : M.Generator i l => v.1) hlist hodd
  refine ⟨O, hO, fun J₁ h₁ J₂ h₂ J₃ h₃ p₁ p₂ p₃ P hP => ?_⟩
  obtain ⟨L, hL, hpar⟩ := hcount J₁ h₁ J₂ h₂ J₃ h₃ p₁ p₂ p₃ P hP
  refine ⟨L, hL, Finsupp.ext fun v => ?_⟩
  rw [triangleMap_single_tmul_single_apply, hpar v, Fintype.card_fin, Finsupp.zero_apply]
  exact (ZMod.natCast_eq_zero_iff_even).2 (heven v)

/-- **Models of the surgery triangle from their parts.**  For small widths the tops are cycles,
every generator has a small triangle to its copy in the same windows, and the domains at the tops
form even lists; then the quadruples of small width are models. -/
theorem hasTriangleModels_of_parts {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {t : ℕ} (F : TriangleFrame S t)
    (hparts : ∀ (hS : _root_.Surface.IsOfType S (t + 1) 0 0),
      (∀ φ, IsPeriodicDomain univ (circleSet F.lower) (circleSet F.coarseSystem) {F.base} φ →
        (∀ v ∈ univ \ (circleSet F.lower ∪ circleSet F.coarseSystem), 0 ≤ φ v) →
        ∀ v ∈ univ \ (circleSet F.lower ∪ circleSet F.coarseSystem), φ v = 0) →
      ∀ (Q K : Set S) (circ : S → Fin (t + 1)) (lo hi : S → ℝ)
        (ch : S → OpenPartialHomeomorph (univ : Set S) ℂ) (q : S → ZMod 4 → S),
        HS.IsFarData F.lower F.coarseSystem Q K circ lo hi ch q →
        ∀ z : Finset S, ↑z ⊆ Q →
          (∀ x ∈ univ \ (circleSet F.lower ∪ circleSet F.coarseSystem), ∃ p ∈ z,
            p ∈ connectedComponentIn (univ \ (circleSet F.lower ∪ circleSet F.coarseSystem)) x) →
          ∃ ε₀ > 0, ∀ ε (hε : 0 < ε) (hε' : ε ≤ 1), ε < ε₀ →
            ∀ (h : F.IsSmall Q K circ lo hi ch q hε hε')
              (hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ)
              (Δ : MultiAnalyticData (F.quadruple h hS hc)),
              ((Δ.pairData 1 2 (by decide)).HoldsForGenericPath fun J =>
                ((F.quadruple h hS hc).pair 1 2 (by decide)).hatDifferential J
                  (Finsupp.single (h.topFirst hS hc) 1) = 0) ∧
              ((Δ.pairData 2 3 (by decide)).HoldsForGenericPath fun J =>
                ((F.quadruple h hS hc).pair 2 3 (by decide)).hatDifferential J
                  (Finsupp.single (h.topSecond hS hc) 1) = 0) ∧
              (∀ v : (F.quadruple h hS hc).Generator 1 3,
                HasEvenTriangles Δ 1 2 3 (h.topFirst hS hc).1 (h.topSecond hS hc).1 v.1) ∧
              (∀ (x : (F.quadruple h hS hc).Generator 0 1)
                  (v : (F.quadruple h hS hc).Generator 0 2) (s u : Fin (t + 1) → ℝ),
                SymmetricProductSpace.mk (fun k => F.lower k (Circle.exp (s k))) = x.1 →
                SymmetricProductSpace.mk (fun k => F.lower k (Circle.exp (u k))) = v.1 →
                SameWindows (circleSet F.lower ∩ circleSet F.coarseSystem) circ lo hi s u →
                  IsSmallTriangle Δ 0 1 2 x.1 (h.topFirst hS hc).1 v.1 z) ∧
              ∀ (y : (F.quadruple h hS hc).Generator 0 3)
                  (v : (F.quadruple h hS hc).Generator 0 2) (s u : Fin (t + 1) → ℝ),
                SymmetricProductSpace.mk (fun k => F.lower k (Circle.exp (s k))) = y.1 →
                SymmetricProductSpace.mk (fun k => F.lower k (Circle.exp (u k))) = v.1 →
                SameWindows (circleSet F.lower ∩ circleSet F.coarseSystem) circ lo hi s u →
                  IsSmallTriangle Δ 0 2 3 v.1 (h.topSecond hS hc).1 y.1 z) :
    HasTriangleModels F := by
  intro hS hcoarse Q K circ lo hi ch q hfar z hzQ hzmeet hzsum
  have : CompactSpace S := hS.compactSpace
  obtain ⟨ε₁, hε₁, hadm⟩ := F.exists_admissible (hS := hS) hfar hcoarse
  obtain ⟨ε₂, hε₂, hall⟩ := hparts hS hcoarse Q K circ lo hi ch q hfar z hzQ hzmeet
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε hε' hlt h hc => ?_⟩
  obtain ⟨had, hvan⟩ := hadm ε hε hε' (hlt.trans_le (min_le_left _ _)) h hc
  refine ⟨had, hvan z hzQ hzsum, fun Δ g hgw hgs => ?_⟩
  obtain ⟨hc₁₂, hc₂₃, heven, hfirst, hsecond⟩ :=
    hall ε hε hε' (hlt.trans_le (min_le_right _ _)) h hc Δ
  have : Finite ((F.quadruple h hS hc).Generator 1 3) := ((F.quadruple h hS hc).pair 1 3 (by decide)).finite_generator
  have : Finite ((F.quadruple h hS hc).Generator 0 1) := ((F.quadruple h hS hc).pair 0 1 (by decide)).finite_generator
  have : Finite ((F.quadruple h hS hc).Generator 0 2) := ((F.quadruple h hS hc).pair 0 2 (by decide)).finite_generator
  have : Finite ((F.quadruple h hS hc).Generator 0 3) := ((F.quadruple h hS hc).pair 0 3 (by decide)).finite_generator
  -- every generator has angles
  have hl : ∀ x : (F.quadruple h hS hc).Generator 0 1, IsSmallTriangle Δ 0 1 2 x.1 (h.topFirst hS hc).1
      (g (Sum.inl x)).1 z := fun x => by
    obtain ⟨s, hs⟩ := exists_reading x
    obtain ⟨u, hu⟩ := exists_reading (g (Sum.inl x))
    exact hfirst x _ s u hs hu (hgw (Sum.inl x) s u hs hu)
  have hr : ∀ y : (F.quadruple h hS hc).Generator 0 3, IsSmallTriangle Δ 0 2 3 (g (Sum.inr y)).1
      (h.topSecond hS hc).1 y.1 z := fun y => by
    obtain ⟨s, hs⟩ := exists_reading y
    obtain ⟨u, hu⟩ := exists_reading (g (Sum.inr y))
    exact hsecond y _ s u hs hu (hgw (Sum.inr y) s u hs hu)
  obtain ⟨O₁, hO₁, hd₁⟩ := exists_nhds_forall_small Δ (fun x => x) (h.topFirst hS hc)
    (fun x => g (Sum.inl x)) hl
  obtain ⟨O₂, hO₂, hd₂⟩ := exists_nhds_forall_small Δ (fun y => g (Sum.inr y))
    (h.topSecond hS hc) (fun y => y) hr
  obtain ⟨O₃, hO₃, hprod⟩ := exists_nhds_forall_even Δ (h.topFirst hS hc) (h.topSecond hS hc) heven
  refine ⟨O₁ ∩ O₂ ∩ O₃, ?_⟩
  exact
    { isFarData := hfar
      miss := h.disjoint_families
      subset := hzQ
      meets := hzmeet
      notMem := fun p hp hm => by
        obtain ⟨i, hi⟩ := mem_iUnion.1 hm
        exact h.notMem_families (hzQ hp) i hi
      vanishes := hvan z hzQ hzsum
      windows := hgw
      separates := hgs
      nhds := inter_mem (inter_mem hO₁ hO₂) hO₃
      cycle₁₂ := hc₁₂
      cycle₂₃ := hc₂₃
      product := fun J₁ m₁ J₂ m₂ J₃ m₃ => hprod J₁ m₁.2 J₂ m₂.2 J₃ m₃.2
      diag₁ := fun J₁ m₁ J₂ m₂ J₃ m₃ => hd₁ J₁ m₁.1.1 J₂ m₂.1.1 J₃ m₃.1.1
      diag₂ := fun J₁ m₁ J₂ m₂ J₃ m₃ => hd₂ J₁ m₁.1.2 J₂ m₂.1.2 J₃ m₃.1.2
      level₁ := fun A hA x => (hl x).level_eq (by decide) (by decide) hA
      level₂ := fun A hA y => by
        have := (hr y).level_eq (by decide) (by decide) hA
        linarith }

end FurtherProofs.DInvariant.FloerAnalysis.Surgery

end
