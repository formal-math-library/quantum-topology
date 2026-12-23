import Canon.Lemmas.LanglandsTheory.UnitAssociative.EdgeScalars
import Canon.Lemmas.LanglandsTheory.UnitAssociative.UnitLine

/-!
# Tensor products on homology in squares of edges

In a square of edges of the family of modules whose restrictions are bijective on homology at
single inputs and do not move the scalars, the large move is a tensor product on homology at a
position if and only if the small one is one there.  At one input a map that is bijective on
homology is one.

## Main results

* `LanglandsTheory.isHomologyTensor_of_bijective_unaryClass`: one input;
* `LanglandsTheory.IsHomologyTensor.of_square`, `LanglandsTheory.IsHomologyTensor.of_square_large`:
  squares.
-/

universe u

open CategoryTheory Simplicial InfinityCat DerivedGeometry DerivedGeometry.Koszul CommDGAlgCat

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [CommRing k]

section Modules

variable {A B : ModuleTuple.{u} k} (G : A ⟶ B) (j : Fin B.index.card)

/-- The value on classes only reads degrees and classes at the inputs. -/
theorem apply_classValue_sigma_congr {β : Sort*} (F : ∀ n, (B.obj j).homology n → β)
    {e e' : Fin A.index.card → ℤ} (ξ : ∀ c, (A.obj c).homology (e c))
    (ξ' : ∀ c, (A.obj c).homology (e' c))
    (h : ∀ c ∈ fibre G.indexHom j,
      (⟨e c, ξ c⟩ : Σ n, (A.obj c).homology n) = ⟨e' c, ξ' c⟩) :
    F _ (classValue G j ξ) = F _ (classValue G j ξ') := by
  obtain ⟨x, rfl⟩ : ∃ x : ∀ c, (A.obj c).cycles (e c), (fun c => QuotientAddGroup.mk (x c)) = ξ :=
    ⟨fun c => (ξ c).out, funext fun c => QuotientAddGroup.out_eq' _⟩
  have H : ∀ c, ∃ x' : (A.obj c).cycles (e' c), c ∈ fibre G.indexHom j →
      e c = e' c ∧ (x c).1 = x'.1 ∧ QuotientAddGroup.mk x' = ξ' c := fun c => by
    by_cases hc : c ∈ fibre G.indexHom j
    · have hd : e c = e' c := congrArg Sigma.fst (h c hc)
      refine ⟨⟨(x c).1, hd ▸ (x c).2⟩, fun _ => ⟨hd, rfl, ?_⟩⟩
      exact eq_of_heq ((Sigma.mk.inj_iff.1 ((apply_mk_congr
        (fun n z => (⟨n, z⟩ : Σ n, (A.obj c).homology n)) hd rfl (x c).2 _).symm.trans
          (h c hc))).2)
    · exact ⟨0, fun hc' => absurd hc' hc⟩
  choose x' hx' using H
  refine (apply_classValue_congr G j F x x' fun c hc => ⟨(hx' c hc).1, (hx' c hc).2.1⟩).trans ?_
  rw [classValue_congr G j (ξ' := ξ') fun c hc => (hx' c hc).2.2]

/-- Over positions with single inputs and onto on homology all families of classes are images of
one family of classes. -/
theorem exists_classes_of_singles {S : Finset (Fin B.index.card)}
    (hS : ∀ d ∈ S, ∃ p, fibre G.indexHom d = {p} ∧
      ∀ (hd : fibre G.indexHom d = {p}) (n : ℤ), Function.Surjective (unaryClass G d hd n))
    {e' : Fin B.index.card → ℤ} (η : ∀ d, (B.obj d).homology (e' d)) :
    ∃ (e : Fin A.index.card → ℤ) (ξ : ∀ c, (A.obj c).homology (e c)), ∀ d ∈ S,
      (⟨_, classValue G d ξ⟩ : Σ n, (B.obj d).homology n) = ⟨e' d, η d⟩ := by
  have H : ∀ c, ∃ (n : ℤ) (u : (A.obj c).homology n), ∀ d ∈ S,
      ∀ hd : fibre G.indexHom d = {c},
        (⟨n, unaryClass G d hd n u⟩ : Σ n, (B.obj d).homology n) = ⟨e' d, η d⟩ := fun c => by
    by_cases hc : ∃ d ∈ S, fibre G.indexHom d = {c}
    · obtain ⟨d, hdS, hd⟩ := hc
      obtain ⟨p, hp, hs⟩ := hS d hdS
      obtain rfl : c = p := Finset.singleton_injective (hd.symm.trans hp)
      obtain ⟨u, hu⟩ := hs hd (e' d) (η d)
      refine ⟨e' d, u, fun d' _ hd' => ?_⟩
      obtain rfl : d' = d := Option.some_injective _
        ((mem_fibre.1 (hd'.symm.subset (Finset.mem_singleton_self c))).symm.trans
          (mem_fibre.1 (hd.symm.subset (Finset.mem_singleton_self c))))
      rw [hu]
    · exact ⟨0, 0, fun d hd hd' => (hc ⟨d, hd, hd'⟩).elim⟩
  choose e ξ hξ using H
  refine ⟨e, ξ, fun d hd => ?_⟩
  obtain ⟨p, hp, -⟩ := hS d hd
  exact (sigma_classValue_unary G hp ξ).trans (hξ p d hd hp)

/-- **At one input a map that is bijective on homology is a tensor product on homology.** -/
theorem isHomologyTensor_of_bijective_unaryClass {i : Fin A.index.card}
    (hi : fibre G.indexHom j = {i}) (hb : ∀ n, Function.Bijective (unaryClass G j hi n)) :
    IsHomologyTensor G j := by
  refine ⟨fun P hP n => ?_, fun φ => ?_⟩
  · refine eq_top_iff.2 fun y _ => ?_
    obtain ⟨x, rfl⟩ := (hb n).2 y
    have hmem := (congrArg (fun s : Σ m, (B.obj j).homology m => s.2 ∈ P s.1)
      (sigma_classValue_unary G hi (Function.update (fun c => (0 : (A.obj c).homology n)) i x))).mp
        (hP _ _)
    rwa [Function.update_self] at hmem
  · let E := fun n => AddEquiv.ofBijective _ (hb n)
    refine ⟨fun n => (φ i n).toAddMonoidHom.comp (E n).symm.toAddMonoidHom, fun e ξ => ?_⟩
    refine (congrArg (fun s : Σ m, (B.obj j).homology m => φ i s.1 ((E s.1).symm s.2))
      (sigma_classValue_unary G hi ξ)).trans ?_
    rw [hi, Finset.prod_singleton]
    exact congrArg (φ i (e i)) ((E (e i)).symm_apply_apply _)

end Modules

variable [Algebra ℚ k] {a b c a' : (moduleFamily k) _⦋0⦌} {f : SSet.Edge a b} {g' : SSet.Edge b c}
  {g : SSet.Edge a a'} {f' : SSet.Edge a' c} {h : SSet.Edge a c}
  (T : SSet.Edge.CompStruct f g' h) (T' : SSet.Edge.CompStruct g f' h)
  {i : Fin (vertexTuple b).index.card} {j : Fin (vertexTuple c).index.card}
  (hi : fibre (levelEdgeMap g').indexHom j = {i})
  (hz : Function.Bijective (zeroHomologyMap (levelEdgeMap g).algHom))
  (hf₀ : ∀ S v, crossing (levelEdgeMap f).indexHom S v = 0)
  (hg₀ : ∀ S v, crossing (levelEdgeMap g).indexHom S v = 0)
  (hg : ∀ d ∈ fibre (levelEdgeMap f').indexHom j, ∃ p,
    fibre (levelEdgeMap g).indexHom d = {p} ∧ ∀ (hd : fibre (levelEdgeMap g).indexHom d = {p})
      (n : ℤ), Function.Bijective (unaryClass (levelEdgeMap g) d hd n))

include T T' hi hf₀ hg₀ in
/-- The classes of the two sides of a square. -/
theorem sigma_classValue_square {e : Fin (vertexTuple a).index.card → ℤ}
    (ξ : ∀ p, ((vertexTuple a).obj p).homology (e p)) :
    (⟨_, unaryClass (levelEdgeMap g') j hi _ (classValue (levelEdgeMap f) i ξ)⟩ :
        Σ n, ((vertexTuple c).obj j).homology n) =
      ⟨_, classValue (levelEdgeMap f') j fun d => classValue (levelEdgeMap g) d ξ⟩ :=
  (sigma_classValue_unary (levelEdgeMap g') hi
    fun m => classValue (levelEdgeMap f) m ξ).symm.trans
    (sigma_classValue_bracketings T T' j (hf₀ _ _) (hg₀ _ _) ξ)

omit [Algebra ℚ k] in
include T T' hi in
/-- The inputs of the large move are those over the inputs of the small one. -/
theorem prod_fibre_square {M : Type*} [CommMonoid M]
    (φ : Fin (vertexTuple a).index.card → M) :
    ∏ d ∈ fibre (levelEdgeMap f').indexHom j, ∏ p ∈ fibre (levelEdgeMap g).indexHom d, φ p =
      ∏ p ∈ fibre (levelEdgeMap f).indexHom i, φ p := by
  classical
  rw [← Finset.prod_biUnion]
  · refine Finset.prod_congr ?_ fun _ _ => rfl
    rw [← fibre_comp_eq (levelEdgeMap g') j hi (levelEdgeMap f), levelEdgeMap_comp_indexHom T,
      ← levelEdgeMap_comp_indexHom T']
    refine Finset.ext fun p => ⟨fun hp => ?_, fun hp => ?_⟩
    · obtain ⟨d, hd, hpd⟩ := Finset.mem_biUnion.1 hp
      exact (isPreimage_fibre _ _ j p).2 ⟨d, hd, mem_fibre.1 hpd⟩
    · obtain ⟨d, hd, hpd⟩ := (isPreimage_fibre _ _ j p).1 hp
      exact Finset.mem_biUnion.2 ⟨d, hd, mem_fibre.2 hpd⟩
  · intro d _ d' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    exact fun p hp hp' =>
      hne (Option.some_injective _ ((mem_fibre.1 hp).symm.trans (mem_fibre.1 hp')))

include T T' hi hz hf₀ hg₀ hg in
/-- **In a square of edges the large move is a tensor product on homology if the small one is.**
The restriction at the end is injective on homology at a single input, that at the start bijective
at single inputs, they regroup nothing, and the one at the start does not move the scalars. -/
theorem IsHomologyTensor.of_square
    (hbi : ∀ n, Function.Injective (unaryClass (levelEdgeMap g') j hi n))
    (H : IsHomologyTensor (levelEdgeMap f') j) :
    IsHomologyTensor (levelEdgeMap f) i := by
  have key := fun {e : Fin (vertexTuple a).index.card → ℤ}
      (ξ : ∀ p, ((vertexTuple a).obj p).homology (e p)) =>
    sigma_classValue_square T T' hi hf₀ hg₀ ξ
  refine ⟨fun P hP n => ?_, fun φ => ?_⟩
  · let P' : ∀ m, AddSubgroup (((vertexTuple c).obj j).homology m) :=
      fun m => (P m).map (unaryClass (levelEdgeMap g') j hi m)
    have hP' : ∀ m, P' m = ⊤ := H.span P' fun e' η => by
      obtain ⟨e, ξ, hξ⟩ := exists_classes_of_singles (levelEdgeMap g)
        (S := fibre (levelEdgeMap f').indexHom j)
        (fun d hd => (hg d hd).imp fun p hp => ⟨hp.1, fun h n => (hp.2 h n).2⟩) η
      refine (apply_classValue_sigma_congr (levelEdgeMap f') j (fun m z => z ∈ P' m) _ η hξ).mp ?_
      exact (congrArg (fun s : Σ m, ((vertexTuple c).obj j).homology m => s.2 ∈ P' s.1) (key ξ)).mp
        ⟨_, hP e ξ, rfl⟩
    refine eq_top_iff.2 fun z _ => ?_
    obtain ⟨w, hw, hwz⟩ :=
      (SetLike.ext_iff.1 (hP' n) (unaryClass (levelEdgeMap g') j hi n z)).2 trivial
    exact hbi n hwz ▸ hw
  · let z := RingEquiv.ofBijective (zeroHomologyMap (levelEdgeMap g).algHom) hz
    have hψ : ∀ d, ∃ ψ : ∀ m : ℤ, ((vertexTuple a').obj d).homology m
        →ₗ[(vertexTuple a').alg.zeroHomology] (vertexTuple a').alg.zeroHomology,
        d ∈ fibre (levelEdgeMap f').indexHom j → ∀ p (hd : fibre (levelEdgeMap g).indexHom d = {p})
          (m : ℤ) (w : ((vertexTuple a).obj p).homology m),
            z.symm (ψ m (unaryClass (levelEdgeMap g) d hd m w)) = φ p m w := fun d => by
      by_cases hd : d ∈ fibre (levelEdgeMap f').indexHom j
      · obtain ⟨p, hp, hb⟩ := hg d hd
        let E := fun m => AddEquiv.ofBijective _ (hb hp m)
        refine ⟨fun m => {
          toFun := fun y => z (φ p m ((E m).symm y))
          map_add' := fun y y' => by simp
          map_smul' := fun r y => ?_ }, fun _ p' hd' m w => ?_⟩
        · obtain ⟨r, rfl⟩ := z.surjective r
          obtain ⟨x, rfl⟩ := (E m).surjective y
          have he : z r • E m x = E m (r • x) :=
            (unaryClass_smul (levelEdgeMap g) hp r x).symm
          rw [he, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply, map_smul, smul_eq_mul,
            map_mul]
          rfl
        · obtain rfl : p' = p := Finset.singleton_injective (hd'.symm.trans hp)
          change z.symm (z (φ p' m ((E m).symm (E m w)))) = _
          rw [AddEquiv.symm_apply_apply, RingEquiv.symm_apply_apply]
      · exact ⟨fun _ => 0, fun hd' => absurd hd' hd⟩
    choose ψ hψ using hψ
    obtain ⟨Φ, hΦ⟩ := H.detect ψ
    refine ⟨fun n => z.symm.toAddEquiv.toAddMonoidHom.comp
      ((Φ n).comp (unaryClass (levelEdgeMap g') j hi n)), fun e ξ => ?_⟩
    refine ((congrArg (fun s : Σ m, ((vertexTuple c).obj j).homology m => z.symm (Φ s.1 s.2))
      (key ξ)).trans ((congrArg z.symm (hΦ _ _)).trans (map_prod z.symm _ _))).trans ?_
    have hfac : ∀ d ∈ fibre (levelEdgeMap f').indexHom j,
        z.symm (ψ d _ (classValue (levelEdgeMap g) d ξ)) =
          ∏ p ∈ fibre (levelEdgeMap g).indexHom d, φ p (e p) (ξ p) := fun d hd => by
      obtain ⟨p, hp, -⟩ := hg d hd
      refine (congrArg (fun s : Σ m, ((vertexTuple a').obj d).homology m =>
        z.symm (ψ d s.1 s.2)) (sigma_classValue_unary (levelEdgeMap g) hp ξ)).trans
        ((hψ d hd p hp _ _).trans ?_)
      rw [hp, Finset.prod_singleton]
    rw [Finset.prod_congr rfl hfac]
    exact prod_fibre_square T T' hi fun p => φ p (e p) (ξ p)

include T T' hi hz hf₀ hg₀ hg in
/-- **In a square of edges the small move is a tensor product on homology if the large one is.** -/
theorem IsHomologyTensor.of_square_large
    (hbi : ∀ n, Function.Bijective (unaryClass (levelEdgeMap g') j hi n))
    (H : IsHomologyTensor (levelEdgeMap f) i) :
    IsHomologyTensor (levelEdgeMap f') j := by
  have key := fun {e : Fin (vertexTuple a).index.card → ℤ}
      (ξ : ∀ p, ((vertexTuple a).obj p).homology (e p)) =>
    sigma_classValue_square T T' hi hf₀ hg₀ ξ
  have hlift := fun {e' : Fin (vertexTuple a').index.card → ℤ}
      (η : ∀ d, ((vertexTuple a').obj d).homology (e' d)) =>
    exists_classes_of_singles (levelEdgeMap g) (S := fibre (levelEdgeMap f').indexHom j)
      (fun d hd => (hg d hd).imp fun p hp => ⟨hp.1, fun h n => (hp.2 h n).2⟩) η
  refine ⟨fun P hP n => ?_, fun ψ => ?_⟩
  · refine eq_top_iff.2 fun y _ => ?_
    obtain ⟨w, rfl⟩ := (hbi n).2 y
    refine (SetLike.ext_iff.1 (H.span (fun m => (P m).comap (unaryClass (levelEdgeMap g') j hi m))
      (fun e ξ => ?_) n) w).2 trivial
    exact (congrArg (fun s : Σ m, ((vertexTuple c).obj j).homology m => s.2 ∈ P s.1) (key ξ)).mpr
      (hP _ _)
  · classical
    let z := RingEquiv.ofBijective (zeroHomologyMap (levelEdgeMap g).algHom) hz
    have hφ : ∀ p, ∃ φ : ∀ m : ℤ, ((vertexTuple a).obj p).homology m
        →ₗ[(vertexTuple a).alg.zeroHomology] (vertexTuple a).alg.zeroHomology,
        ∀ d ∈ fibre (levelEdgeMap f').indexHom j,
          ∀ (hd : fibre (levelEdgeMap g).indexHom d = {p}) (m : ℤ)
            (w : ((vertexTuple a).obj p).homology m),
            z (φ m w) = ψ d m (unaryClass (levelEdgeMap g) d hd m w) := fun p => by
      by_cases hp : ∃ d ∈ fibre (levelEdgeMap f').indexHom j,
          fibre (levelEdgeMap g).indexHom d = {p}
      · obtain ⟨d, -, hd⟩ := hp
        refine ⟨fun m => {
          toFun := fun w => z.symm (ψ d m (unaryClass (levelEdgeMap g) d hd m w))
          map_add' := fun w w' => by simp
          map_smul' := fun r w => ?_ }, fun d' _ hd' m w => ?_⟩
        · rw [unaryClass_smul (levelEdgeMap g) hd r w, map_smul, smul_eq_mul, map_mul]
          exact congrArg (· * _) (z.symm_apply_apply r)
        · obtain rfl : d' = d := Option.some_injective _
            ((mem_fibre.1 (hd'.symm.subset (Finset.mem_singleton_self p))).symm.trans
              (mem_fibre.1 (hd.symm.subset (Finset.mem_singleton_self p))))
          exact z.apply_symm_apply _
      · exact ⟨fun _ => 0, fun d hdj hd => absurd ⟨d, hdj, hd⟩ hp⟩
    choose φ hφ using hφ
    obtain ⟨Φ, hΦ⟩ := H.detect φ
    let E := fun n => AddEquiv.ofBijective _ (hbi n)
    refine ⟨fun n => z.toAddEquiv.toAddMonoidHom.comp ((Φ n).comp (E n).symm.toAddMonoidHom),
      fun e' η => ?_⟩
    obtain ⟨e, ξ, hξ⟩ := hlift η
    let G : ∀ m, ((vertexTuple c).obj j).homology m → (vertexTuple a').alg.zeroHomology :=
      fun m y => z (Φ m ((E m).symm y))
    change G _ (classValue (levelEdgeMap f') j η) = _
    refine (apply_classValue_sigma_congr (levelEdgeMap f') j G _ η hξ).symm.trans
      ((congrArg (fun s : Σ m, ((vertexTuple c).obj j).homology m => G s.1 s.2) (key ξ)).symm.trans
        ?_)
    change z (Φ _ ((E _).symm (E _ (classValue (levelEdgeMap f) i ξ)))) = _
    rw [AddEquiv.symm_apply_apply]
    rw [hΦ, ← prod_fibre_square T T' hi fun p => φ p (e p) (ξ p), map_prod]
    refine Finset.prod_congr rfl fun d hd => ?_
    obtain ⟨p, hp, -⟩ := hg d hd
    rw [hp, Finset.prod_singleton, hφ p d hd hp]
    exact congrArg (fun s : Σ m, ((vertexTuple a').obj d).homology m => ψ d s.1 s.2)
      ((sigma_classValue_unary (levelEdgeMap g) hp ξ).symm.trans (hξ d hd))

end LanglandsTheory

end
