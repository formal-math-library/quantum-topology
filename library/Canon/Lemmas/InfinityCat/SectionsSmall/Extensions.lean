import Canon.Lemmas.InfinityCat.PrismLifting
import Canon.Lemmas.InfinityCat.SmallModel

/-!
# Small extensions on small simplicial sets, absolutely and relative to an inner fibration

In a quasicategory with small fillers, the small model on the image of a map shows that maps on a
simplicial subset with all the vertices have small extensions to any larger simplicial set with
small sets of simplices.  For an inner fibration `p : E ⟶ D` of quasicategories with small fillers
it follows that the extensions lying over a fixed map to `D` fall into a small set of classes for
homotopy over that map: an extension is recorded by a representative `r` of its class in `E` and
by a representative of the class of the projected homotopy to `r`, and two extensions with the
same record are compared by lifting the homotopy between the two projected homotopies from its
end `r`.

## Main results

* `InfinityCat.small_hom`: maps between simplicial sets with small sets of simplices form a small
  type.
* `InfinityCat.HasSmallFillers.hasSmallExtensions_of_small`: small extensions on small simplicial
  sets.
* `InfinityCat.exists_small_lifts`: small sets of lifts up to homotopy over the base.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {X E D B : SSet.{u}}

/-- The maps between simplicial sets with small sets of simplices form a small type. -/
theorem small_hom (hB : ∀ d, Small.{w} (B.obj d)) (hX : ∀ d, Small.{w} (X.obj d)) :
    Small.{w} (B ⟶ X) := by
  have : ∀ m : ℕ, Small.{w} (B _⦋m⦌ → X _⦋m⦌) := fun m => by
    have := hB (op ⦋m⦌)
    have := hX (op ⦋m⦌)
    infer_instance
  refine small_of_injective (β := ∀ m : ℕ, B _⦋m⦌ → X _⦋m⦌)
    (f := fun φ m b => φ.app _ b) fun φ ψ h => ?_
  ext ⟨⟨m⟩⟩ b
  exact congrFun (congrFun h m) b

/-- Maps to a quasicategory with small fillers on a simplicial subset with all the vertices have
small extensions to any larger simplicial set with small sets of simplices. -/
theorem HasSmallFillers.hasSmallExtensions_of_small [Quasicategory X]
    (hX : HasSmallFillers.{w} X) (hB : ∀ d, Small.{w} (B.obj d)) (A : B.Subcomplex)
    (hA : ∀ b : B _⦋0⦌, b ∈ A.obj (op ⦋0⦌)) (a : (A : SSet.{u}) ⟶ X) :
    HasSmallExtensions.{w} A a := by
  have h₀ : ∀ d, Small.{w} ((Subcomplex.range a).obj d) := fun d => by
    have := hB d
    have : Small.{w} ((A : SSet.{u}).obj d) := small_subset (Set.subset_univ (A.obj d))
    exact small_range (a.app d)
  obtain ⟨J, hJ₀, hJ, -, hmodel⟩ := hX.exists_smallModel _ h₀
  have : Small.{w} (B ⟶ (J : SSet.{u})) := small_hom hB hJ
  refine ⟨{g | Subcomplex.range g ≤ J ∧ A.ι ≫ g = a},
    small_of_injective (f := fun g => Subcomplex.lift g.1 g.2.1)
      fun g g' h => Subtype.ext ?_, fun g hg => hg.2, fun f hf => ?_⟩
  · rw [← Subcomplex.lift_ι g.1 g.2.1, ← Subcomplex.lift_ι g'.1 g'.2.1]
    exact congrArg (· ≫ J.ι) h
  · obtain ⟨g, hg, hfg⟩ := hmodel B A hA f (hf.symm ▸ hJ₀)
    exact ⟨g, ⟨hg, hfg.comp_eq.trans hf⟩, hfg⟩

variable {p : E ⟶ D}

/-- Two homotopies relative to `A` towards one map whose projections are homotopic relative to
`A` and the ends give a homotopy, relative to `A` and over the common projection, between their
beginnings. -/
theorem exists_homotopy_over [Quasicategory D] [InnerFibration p] {A : B.Subcomplex}
    (hA : ∀ b : B _⦋0⦌, b ∈ A.obj (op ⦋0⦌)) {f e r : B ⟶ E} {g : B ⟶ D} (hfg : f ≫ p = g)
    {H K : B ⊗ Δ[1] ⟶ E} (H₀ : ι₀ ≫ H = f) (H₁ : ι₁ ≫ H = r)
    (HA : (A.ι ▷ Δ[1]) ≫ H = fst (A : SSet.{u}) Δ[1] ≫ A.ι ≫ f) (K₀ : ι₀ ≫ K = e)
    (K₁ : ι₁ ≫ K = r) (KA : (A.ι ▷ Δ[1]) ≫ K = fst (A : SSet.{u}) Δ[1] ≫ A.ι ≫ e)
    (h : RelHomotopic (A.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)) (H ≫ p) (K ≫ p)) :
    ∃ L : B ⊗ Δ[1] ⟶ E, ι₀ ≫ L = f ∧ ι₁ ≫ L = e ∧
      (A.ι ▷ Δ[1]) ≫ L = fst (A : SSet.{u}) Δ[1] ≫ A.ι ≫ f ∧ L ≫ p = fst B Δ[1] ≫ g := by
  obtain ⟨W, hW₀, hW₁, hWU⟩ := h
  let U : (B ⊗ Δ[1] : SSet.{u}).Subcomplex :=
    A.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  have hAf : A.ι ≫ e = A.ι ≫ f := by
    have hf : A.ι ≫ r = A.ι ≫ f := RelHomotopic.comp_eq ⟨H, H₀, H₁, HA⟩
    rw [← hf, RelHomotopic.comp_eq ⟨K, K₀, K₁, KA⟩]
  have hWU' : ∀ d (b : B.obj d) (t s : (Δ[1] : SSet.{u}).obj d), (b, t) ∈ U.obj d →
      W.app d ((b, t), s) = p.app d (H.app d (b, t)) := fun d b t s hbt =>
    congrArg (fun φ : (U : SSet.{u}) ⊗ Δ[1] ⟶ D => φ.app d (⟨(b, t), hbt⟩, s)) hWU
  have hU : ∀ z : (B ⊗ Δ[1] : SSet.{u}) _⦋0⦌, z ∈ U.obj (op ⦋0⦌) := fun z =>
    (Subcomplex.mem_unionProd_iff _ _ z).2 (Or.inr (hA z.1))
  obtain ⟨G, hG₀, hG₁, hGA⟩ := exists_glueEnds (A.preimage (fst B Δ[1]))
    (fst _ _ ≫ (A.preimage (fst B Δ[1])).ι ≫ fst B Δ[1] ≫ f) H K (by
      ext d ⟨⟨b, t⟩, hb⟩
      exact (congrArg (fun φ : (A : SSet.{u}) ⊗ Δ[1] ⟶ E => φ.app d (⟨b, hb⟩, t)) HA).symm) (by
      ext d ⟨⟨b, t⟩, hb⟩
      exact ((congrArg (fun φ : (A : SSet.{u}) ⊗ Δ[1] ⟶ E => φ.app d (⟨b, hb⟩, t)) KA).trans
        (congrArg (fun φ : (A : SSet.{u}) ⟶ E => φ.app d ⟨b, hb⟩) hAf)).symm)
  -- coordinates `(t, (b, s))`: the end `t = 1` is `r`, the sides `s = 0, 1` are `H` and `K`
  let arr : Δ[1] ⊗ (B ⊗ Δ[1]) ⟶ (B ⊗ Δ[1]) ⊗ Δ[1] :=
    lift (lift (snd _ _ ≫ fst _ _) (fst _ _)) (snd _ _ ≫ snd _ _)
  let g' : Δ[1] ⊗ (U : SSet.{u}) ⟶ E :=
    Subcomplex.lift (Δ[1] ◁ U.ι ≫ arr) (by
      rintro d _ ⟨⟨t, z⟩, rfl⟩
      rcases (Subcomplex.mem_unionProd_iff _ _ z.1).1 z.2 with hz | hz
      · exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl hz)
      · exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr hz)) ≫ G
  have hg'p : g' ≫ p = Δ[1] ◁ U.ι ≫ arr ≫ W := by
    ext d ⟨t, ⟨⟨b, s⟩, hz⟩⟩
    change p.app d (G.app d _) = W.app d ((b, t), s)
    rcases (Subcomplex.mem_unionProd_iff _ _ (b, s)).1 hz with hs | hb
    · obtain ⟨i, rfl⟩ := exists_eq_endSimplex_of_mem_boundary hs
      obtain rfl | rfl : i = 0 ∨ i = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
      · exact (congrArg (p.app d) (hG₀ d _ rfl)).trans
          (congrArg (fun φ : B ⊗ Δ[1] ⟶ D => φ.app d (b, t)) hW₀).symm
      · exact (congrArg (p.app d) (hG₁ d _ rfl)).trans
          (congrArg (fun φ : B ⊗ Δ[1] ⟶ D => φ.app d (b, t)) hW₁).symm
    · refine (congrArg (p.app d)
        (hGA d ⟨((b, t), s), (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr hb)⟩ hb)).trans ?_
      refine Eq.trans ?_ (hWU' d b t s ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr hb))).symm
      exact congrArg (p.app d)
        (congrArg (fun φ : (A : SSet.{u}) ⊗ Δ[1] ⟶ E => φ.app d (⟨b, hb⟩, t)) HA).symm
  have hend : ∀ d (b : B.obj d) (i : Fin 2),
      ((b, endSimplex d i) : (B ⊗ Δ[1] : SSet.{u}).obj d) ∈ U.obj d := fun d b i =>
    (Subcomplex.mem_unionProd_iff _ _ _).2
      (Or.inl ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])))
  obtain ⟨l, hlg, -, hlp⟩ := exists_lift_homotopy_one (p := p) U hU g' (fst B Δ[1] ≫ r)
    (arr ≫ W) (by
      ext d ⟨⟨b, s⟩, hz⟩
      change G.app d _ = r.app d b
      rcases (Subcomplex.mem_unionProd_iff _ _ (b, s)).1 hz with hs | hb
      · obtain ⟨i, rfl⟩ := exists_eq_endSimplex_of_mem_boundary hs
        obtain rfl | rfl : i = 0 ∨ i = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
        · exact (hG₀ d _ rfl).trans (congrArg (fun φ : B ⟶ E => φ.app d b) H₁)
        · exact (hG₁ d _ rfl).trans (congrArg (fun φ : B ⟶ E => φ.app d b) K₁)
      · exact (hGA d ⟨((b, endSimplex d 1), s), (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr hb)⟩
          hb).trans ((congrArg (fun φ : (A : SSet.{u}) ⟶ E => φ.app d ⟨b, hb⟩)
          (RelHomotopic.comp_eq ⟨H, H₀, H₁, HA⟩)).symm))
    hg'p (by
      ext d ⟨b, s⟩
      change p.app d (r.app d b) = W.app d ((b, endSimplex d 1), s)
      rw [hWU' d b _ s (hend d b 1), ← H₁]
      rfl)
    fun n z _ hz => by
      refine nonempty_invStruct_of_eq
        (z := f.app _ (B.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))).op z.1)) ?_
      refine (hGA (op ⦋1⦌) _ (A.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (hA _))).trans ?_
      change f.app _ (B.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
        (B.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))).op z.1)) = _
      rw [NatTrans.naturality_apply, show SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0
        from Subsingleton.elim _ _]
      rfl
  refine ⟨lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ l, ?_, ?_, ?_, ?_⟩
  · ext d b
    exact (congrArg (fun φ : Δ[1] ⊗ (U : SSet.{u}) ⟶ E =>
      φ.app d (endSimplex d 0, ⟨(b, endSimplex d 0), hend d b 0⟩)) hlg).trans
      ((hG₀ d _ rfl).trans (congrArg (fun φ : B ⟶ E => φ.app d b) H₀))
  · ext d b
    exact (congrArg (fun φ : Δ[1] ⊗ (U : SSet.{u}) ⟶ E =>
      φ.app d (endSimplex d 0, ⟨(b, endSimplex d 1), hend d b 1⟩)) hlg).trans
      ((hG₁ d _ rfl).trans (congrArg (fun φ : B ⟶ E => φ.app d b) K₀))
  · ext d ⟨⟨b, hb⟩, s⟩
    exact (congrArg (fun φ : Δ[1] ⊗ (U : SSet.{u}) ⟶ E =>
      φ.app d (endSimplex d 0, ⟨(b, s), (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr hb)⟩))
      hlg).trans (hGA d ⟨((b, endSimplex d 0), s), (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr hb)⟩
        hb)
  · ext d ⟨b, s⟩
    refine (congrArg (fun φ : Δ[1] ⊗ (B ⊗ Δ[1]) ⟶ D => φ.app d (endSimplex d 0, (b, s))) hlp).trans
      ?_
    change W.app d ((b, endSimplex d 0), s) = g.app d b
    rw [hWU' d b _ s (hend d b 0), ← hfg, ← H₀]
    rfl

/-- For an inner fibration of quasicategories with small fillers, a map on a simplicial subset
with all the vertices of one with small sets of simplices has, over a fixed map to the base, a
small set of extensions that meets every class of extensions under homotopy over that map
relative to the subset. -/
theorem exists_small_lifts [Quasicategory E] [Quasicategory D] [InnerFibration p]
    (hE : HasSmallFillers.{w} E) (hD : HasSmallFillers.{w} D) (hB : ∀ d, Small.{w} (B.obj d))
    (A : B.Subcomplex) (hA : ∀ b : B _⦋0⦌, b ∈ A.obj (op ⦋0⦌)) (a : (A : SSet.{u}) ⟶ E)
    (g : B ⟶ D) :
    ∃ R : Set (B ⟶ E), Small.{w} R ∧ (∀ r ∈ R, A.ι ≫ r = a ∧ r ≫ p = g) ∧
      ∀ f : B ⟶ E, A.ι ≫ f = a → f ≫ p = g → ∃ r ∈ R, ∃ L : B ⊗ Δ[1] ⟶ E,
        ι₀ ≫ L = f ∧ ι₁ ≫ L = r ∧
          (A.ι ▷ Δ[1]) ≫ L = fst (A : SSet.{u}) Δ[1] ≫ A.ι ≫ f ∧ L ≫ p = fst B Δ[1] ≫ g := by
  classical
  let U : (B ⊗ Δ[1] : SSet.{u}).Subcomplex :=
    A.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  have hU : ∀ z : (B ⊗ Δ[1] : SSet.{u}) _⦋0⦌, z ∈ U.obj (op ⦋0⦌) := fun z =>
    (Subcomplex.mem_unionProd_iff _ _ z).2 (Or.inr (hA z.1))
  have hB' : ∀ d, Small.{w} ((B ⊗ Δ[1] : SSet.{u}).obj d) := fun d => by
    have := hB d
    obtain ⟨⟨m⟩⟩ := d
    have : Small.{w} ((Δ[1] : SSet.{u}) _⦋m⦌) := Countable.toSmall _
    exact small_prod (α := B _⦋m⦌) (β := (Δ[1] : SSet.{u}) _⦋m⦌)
  obtain ⟨R₀, hR₀, hR₀a, hR₀cov⟩ := hE.hasSmallExtensions_of_small hB A hA a
  -- the possible records: `r` and the class of a homotopy from `g` to its projection
  let Lift : (B ⊗ Δ[1] ⟶ D) → (B ⟶ E) → (B ⟶ E) → Prop := fun q r f =>
    A.ι ≫ f = a ∧ f ≫ p = g ∧ ∃ H : B ⊗ Δ[1] ⟶ E, ι₀ ≫ H = f ∧ ι₁ ≫ H = r ∧
      (A.ι ▷ Δ[1]) ≫ H = fst (A : SSet.{u}) Δ[1] ≫ A.ι ≫ f ∧ RelHomotopic U (H ≫ p) q
  have hQ : ∀ r : R₀, ∃ Q : Set (B ⊗ Δ[1] ⟶ D), Small.{w} Q ∧
      ∀ f, A.ι ≫ f = a → f ≫ p = g → ∀ H : B ⊗ Δ[1] ⟶ E, ι₀ ≫ H = f → ι₁ ≫ H = r.1 →
        (A.ι ▷ Δ[1]) ≫ H = fst (A : SSet.{u}) Δ[1] ≫ A.ι ≫ f →
          ∃ q ∈ Q, RelHomotopic U (H ≫ p) q := by
    intro r
    by_cases hne : ∃ H : B ⊗ Δ[1] ⟶ E, (ι₀ ≫ H) ≫ p = g ∧ ι₁ ≫ H = r.1 ∧
        (A.ι ▷ Δ[1]) ≫ H = fst (A : SSet.{u}) Δ[1] ≫ a
    · obtain ⟨H', h₀', h₁', hA'⟩ := hne
      obtain ⟨Q, hQ, -, hQcov⟩ := hD.hasSmallExtensions_of_small hB' U hU (U.ι ≫ H' ≫ p)
      refine ⟨Q, hQ, fun f hf hfg H H₀ H₁ HA => hQcov _ ?_⟩
      ext d ⟨⟨b, t⟩, hbt⟩
      change p.app d (H.app d (b, t)) = p.app d (H'.app d (b, t))
      rcases (Subcomplex.mem_unionProd_iff _ _ (b, t)).1 hbt with ht | hb
      · obtain ⟨i, rfl⟩ := exists_eq_endSimplex_of_mem_boundary ht
        obtain rfl | rfl : i = 0 ∨ i = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
        · exact (congrArg (fun φ : B ⟶ D => φ.app d b) (show (ι₀ ≫ H) ≫ p = g by rw [H₀, hfg])).trans
            (congrArg (fun φ : B ⟶ D => φ.app d b) h₀').symm
        · exact congrArg (p.app d) ((congrArg (fun φ : B ⟶ E => φ.app d b) H₁).trans
            (congrArg (fun φ : B ⟶ E => φ.app d b) h₁').symm)
      · refine congrArg (p.app d) ?_
        refine (congrArg (fun φ : (A : SSet.{u}) ⊗ Δ[1] ⟶ E => φ.app d (⟨b, hb⟩, t)) HA).trans
          (Eq.trans ?_
            (congrArg (fun φ : (A : SSet.{u}) ⊗ Δ[1] ⟶ E => φ.app d (⟨b, hb⟩, t)) hA').symm)
        exact congrArg (fun φ : (A : SSet.{u}) ⟶ E => φ.app d ⟨b, hb⟩) hf
    · refine ⟨∅, inferInstance, fun f hf hfg H H₀ H₁ HA => (hne ⟨H, ?_, H₁, ?_⟩).elim⟩
      · rw [H₀, hfg]
      · rw [HA, hf]
  choose Q hQsmall hQcov using hQ
  let T : Set (Σ r : R₀, Q r) := {c | ∃ f, Lift c.2.1 c.1.1 f}
  have : ∀ r, Small.{w} (Q r) := hQsmall
  refine ⟨Set.range fun c : T => c.2.choose, small_range _, ?_, fun f hf hfg => ?_⟩
  · rintro _ ⟨c, rfl⟩
    exact ⟨c.2.choose_spec.1, c.2.choose_spec.2.1⟩
  obtain ⟨r, hr, H, H₀, H₁, HA⟩ := hR₀cov f hf
  obtain ⟨q, hq, hHq⟩ := hQcov ⟨r, hr⟩ f hf hfg H H₀ H₁ HA
  let c : T := ⟨⟨⟨r, hr⟩, ⟨q, hq⟩⟩, f, hf, hfg, H, H₀, H₁, HA, hHq⟩
  obtain ⟨-, -, K, K₀, K₁, KA, hKq⟩ := c.2.choose_spec
  exact ⟨_, ⟨c, rfl⟩, exists_homotopy_over hA hfg H₀ H₁ HA K₀ K₁ KA
    (RelHomotopic.trans hU hHq (hKq.symm hU))⟩

end InfinityCat
