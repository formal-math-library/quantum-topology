import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.NaturalRetract

/-!
# Multiplicities under an additive functor

An additive endofunctor `G` of a finite semisimple category multiplies lengths by a bounded
factor only, so a non-zero object `Q` is contained boundedly often in `G Q`, with a bound that
depends on `G` alone.

* `FurtherProofs.MultifusionClassification.Etale.exists_bound_of_retracts`: the bound for objects.
* `FurtherProofs.MultifusionClassification.Etale.exists_bound`: the bound for images of
  endomorphisms.
-/

universe w v u

open CategoryTheory Limits

namespace FurtherProofs.MultifusionClassification.Etale


variable {k : Type w} [Field k] {T : Type u} [Category.{v} T] [Preadditive T] [Linear k T]

/-- The morphisms into an object from representatives of the simple objects. -/
abbrev Pieces (s : Finset T) (X : T) : Type (max u v) := ∀ S : s, (S.1 ⟶ X)

/-- Composition with a morphism. -/
def Pieces.post (k : Type w) [Field k] [Linear k T] (s : Finset T) {X Y : T} (f : X ⟶ Y) :
    Pieces s X →ₗ[k] Pieces s Y :=
  LinearMap.pi fun S => (Linear.rightComp k S.1 f).comp (LinearMap.proj S)

@[simp]
theorem Pieces.post_apply {s : Finset T} {X Y : T} (f : X ⟶ Y) (v : Pieces s X) (S : s) :
    Pieces.post k s f v S = v S ≫ f := rfl

/-- In a finite semisimple category a non-zero object is contained only boundedly often in its
image under an additive functor. -/
theorem exists_bound_of_retracts (h : Linear.IsFiniteSemisimple k T) (G : T ⥤ T) [G.Additive] :
    ∃ c : ℕ, ∀ (Q : T) (N : ℕ) (s : Fin N → (Q ⟶ G.obj Q)) (r : Fin N → (G.obj Q ⟶ Q)),
      𝟙 Q ≠ 0 → (∀ i, s i ≫ r i = 𝟙 Q) → (∀ i j, i ≠ j → s i ≫ r j = 0) → N ≤ c := by
  classical
  have := h.1
  have := h.2.1
  obtain ⟨s₀, hs₀⟩ := h.2.2
  let ℓ (X : T) : ℕ := Module.finrank k (Pieces s₀ X)
  have hℓ {X Y : T} (e : X ≅ Y) : ℓ X ≤ ℓ Y :=
    LinearMap.finrank_le_finrank_of_injective (f := Pieces.post k s₀ e.hom) fun v w hvw =>
      funext fun S => by simpa using congrFun hvw S
  refine ⟨s₀.sup fun S => ℓ (G.obj S), fun Q N s r hQ hsr hsr' => ?_⟩
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := IsPresemisimple.isSemisimpleObject Q
  let ι (a) : S a ⟶ Q := b.ι a ≫ e.hom
  let p (a) : Q ⟶ S a := e.inv ≫ b.π a
  have hι (a) : ι a ≫ p a = 𝟙 (S a) := by simp [ι, p]
  have hι' (a a') (haa : a ≠ a') : ι a ≫ p a' = 0 := by
    simp [ι, p, bicone_ι_π_ne b haa]
  have hsum : ∑ a, p a ≫ ι a = 𝟙 Q := by
    have := IsBilimit.total hb
    calc _ = e.inv ≫ (∑ a, b.π a ≫ b.ι a) ≫ e.hom := by
          simp [Preadditive.sum_comp, Preadditive.comp_sum, ι, p]
      _ = _ := by rw [this]; simp
  -- the multiplicity is additive and positive
  have h1 : N * (∑ a, ℓ (S a)) ≤ ∑ a, ℓ (G.obj (S a)) := by
    have hN : N * (∑ a, ℓ (S a)) = Module.finrank k (Fin N → ∀ a, Pieces s₀ (S a)) := by
      simp [ℓ, Module.finrank_pi_fintype]
    have hG : ∑ a, ℓ (G.obj (S a)) = Module.finrank k (∀ a, Pieces s₀ (G.obj (S a))) := by
      simp [ℓ, Module.finrank_pi_fintype]
    rw [hN, hG]
    let φ : (Fin N → ∀ a, Pieces s₀ (S a)) →ₗ[k] ∀ a, Pieces s₀ (G.obj (S a)) :=
      LinearMap.pi fun c => ∑ i, ∑ a, (Pieces.post k s₀ (ι a ≫ s i ≫ G.map (p c))).comp
        ((LinearMap.proj (φ := fun a => Pieces s₀ (S a)) a).comp
          (LinearMap.proj (φ := fun _ : Fin N => ∀ a, Pieces s₀ (S a)) i))
    refine LinearMap.finrank_le_finrank_of_injective (f := φ) ?_
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    funext j a X
    have hv' (c) : ∑ i, ∑ a, v i a X ≫ ι a ≫ s i ≫ G.map (p c) = 0 := by
      have := congrFun (congrFun hv c) X
      simpa [φ] using this
    have hv'' : ∑ i, ∑ a, v i a X ≫ ι a ≫ s i = 0 := by
      have : ∑ c, (∑ i, ∑ a, v i a X ≫ ι a ≫ s i ≫ G.map (p c)) ≫ G.map (ι c) = 0 :=
        Finset.sum_eq_zero fun c _ => by rw [hv', zero_comp]
      refine Eq.trans (Eq.symm ?_) this
      simp only [Preadditive.sum_comp, Category.assoc, ← G.map_comp]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hG' : ∑ c, G.map (p c ≫ ι c) = 𝟙 _ := by rw [← Functor.map_sum, hsum, G.map_id]
      simp only [← Category.assoc]
      rw [← Preadditive.comp_sum, hG', Category.comp_id]
    have h3 := congrArg (· ≫ r j ≫ p a) hv''
    simp only [Preadditive.sum_comp, Category.assoc, zero_comp] at h3
    rw [Finset.sum_eq_single j (fun i _ hi => Finset.sum_eq_zero fun a _ => by
      rw [reassoc_of% hsr' i j hi]; simp) (by simp), Finset.sum_eq_single a (fun a' _ ha => by
      rw [reassoc_of% hsr j, hι' _ _ ha, comp_zero]) (by simp), reassoc_of% hsr j, hι] at h3
    simpa using h3
  have h2 (a) : 1 ≤ ℓ (S a) := by
    obtain ⟨S', hS', ⟨e'⟩⟩ := hs₀ (S a) (hS a)
    have : Simple (S a) := hS a
    let v : Pieces s₀ (S a) := Function.update (fun _ => 0) ⟨S', hS'⟩ e'.inv
    have hv : v ≠ 0 := fun h0 => by
      have := congrFun h0 ⟨S', hS'⟩
      simp only [v, Function.update_self] at this
      exact id_nonzero (S a) (by rw [← e'.hom_inv_id, this]; simp)
    have : Nontrivial (Pieces s₀ (S a)) := ⟨v, 0, hv⟩
    exact Module.finrank_pos
  have h3 (a) : ℓ (G.obj (S a)) ≤ s₀.sup fun S => ℓ (G.obj S) := by
    obtain ⟨S', hS', ⟨e'⟩⟩ := hs₀ (S a) (hS a)
    exact (hℓ (G.mapIso e')).trans (Finset.le_sup (f := fun S => ℓ (G.obj S)) hS')
  have hn : 0 < n := by
    rcases n.eq_zero_or_pos with rfl | hn
    · exact absurd (by simpa using hsum.symm) hQ
    · exact hn
  have h4 : N * n ≤ n * s₀.sup fun S => ℓ (G.obj S) := by
    refine (Nat.mul_le_mul_left N ?_).trans (h1.trans ?_)
    · simpa using Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => h2 a
    · simpa using Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => h3 a
  exact Nat.le_of_mul_le_mul_right (h4.trans_eq (mul_comm _ _)) hn

/-- In a finite semisimple category the image of a non-zero endomorphism is contained only
boundedly often in its image under an additive functor. -/
theorem exists_bound (h : Linear.IsFiniteSemisimple k T) (G : T ⥤ T) [G.Additive] :
    ∃ c : ℕ, ∀ {B : T} (L : B ⟶ B) {N : ℕ} (s : Fin N → (B ⟶ G.obj B))
      (r : Fin N → (G.obj B ⟶ B)), L ≠ 0 → (∀ i, L ≫ s i = s i ≫ G.map L) →
      (∀ i, L ≫ s i ≫ r i = L) → (∀ i j, i ≠ j → L ≫ s i ≫ r j = 0) → N ≤ c := by
  obtain ⟨c, hc⟩ := exists_bound_of_retracts h G
  refine ⟨c, fun {B} L N s r hL hs hsr hsr' => ?_⟩
  have := h.1
  obtain ⟨g, hg⟩ := h.exists_regular L
  obtain ⟨Q, i, p, hip, hpi⟩ := IsIdempotentComplete.idempotents_split B (L ≫ g)
    (by rw [Category.assoc, reassoc_of% hg])
  have hL' : p ≫ i ≫ L = L := by rw [reassoc_of% hpi, hg]
  have hQ : (i ≫ L) ≫ g ≫ p = 𝟙 Q := by
    rw [Category.assoc, ← Category.assoc L, ← hpi, Category.assoc, hip, Category.comp_id, hip]
  have hcut (a) : i ≫ L ≫ s a = (i ≫ s a ≫ G.map p) ≫ G.map (i ≫ L) := by
    rw [Category.assoc, Category.assoc, ← G.map_comp, hL', hs]
  have hcut' {X : T} (f f' : B ⟶ X) (hf : L ≫ f = L ≫ f') : i ≫ L ≫ f = i ≫ L ≫ f' := by rw [hf]
  refine hc Q N (fun a => i ≫ s a ≫ G.map p) (fun a => G.map (i ≫ L) ≫ r a ≫ g ≫ p) ?_ ?_ ?_
  · intro h0
    refine hL ?_
    rw [← hL', ← Category.id_comp (i ≫ L), h0]
    simp
  · intro a
    rw [← Category.assoc, ← hcut, ← hQ]
    simp only [Category.assoc]
    rw [reassoc_of% hsr a]
  · intro a a' haa
    rw [← Category.assoc, ← hcut]
    simp only [Category.assoc]
    rw [reassoc_of% hsr' a a' haa]
    simp

end FurtherProofs.MultifusionClassification.Etale
