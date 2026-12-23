/-
Paths of unordered tuples with two or more entries in each component they meet.
-/
import Canon.Lemmas.FloerAnalysis.CLS.PathHomotopy
import Canon.Lemmas.FloerAnalysis.CLS.PathPotential

/-!
# Tuples spread over the components

On a surface with several components the symmetric product contains the products of those of the
components.  When every entry of a tuple of paths shares its component with another one, two such
tuples with the same ends up to order have homotopic images in the symmetric product as soon as
their sums agree for all additive invariants of paths of the surface: an invariant of one
component extends by zero to the others.

## Main results

* `FloerAnalysis.PathHomotopy.homotopic_of_paired`: the homotopy.
-/

noncomputable section

namespace FloerAnalysis.PathHomotopy

open Set Topology SymmetricProductSpace

universe u

variable {S : Type u} [TopologicalSpace S] {d : ℕ}

section Glue

variable {κ : Type*} (U : κ → Set S) {n : κ → ℕ} {c : Fin d → κ}
  (e : ∀ j, Fin (n j) ≃ {k // c k = j})

/-- The tuple of all entries of a family of tuples, one for each block. -/
def glueTuple (t : ∀ j, Fin (n j) → U j) (k : Fin d) : S :=
  t (c k) ((e (c k)).symm ⟨k, rfl⟩)

omit [TopologicalSpace S] in
/-- The entry in the place of a member of a block. -/
theorem glueTuple_apply (t : ∀ j, Fin (n j) → U j) (j : κ) (w : {k // c k = j}) :
    glueTuple U e t w.1 = t j ((e j).symm w) := by
  obtain ⟨k, rfl⟩ := w
  rfl

/-- Unordered tuples of the blocks give an unordered tuple of the surface, continuously. -/
theorem exists_glue :
    ∃ G : C((∀ j, SymmetricProductSpace (U j) (n j)), SymmetricProductSpace S d),
      ∀ t : ∀ j, Fin (n j) → U j,
        G (fun j => SymmetricProductSpace.mk (t j)) = SymmetricProductSpace.mk (glueTuple U e t) := by
  have hq : IsOpenQuotientMap (Pi.map fun j =>
      (SymmetricProductSpace.mk : (Fin (n j) → U j) → SymmetricProductSpace (U j) (n j))) :=
    IsOpenQuotientMap.piMap fun _ => isOpenQuotientMap_mk
  have hwd : ∀ s t : ∀ j, Fin (n j) → U j,
      (∀ j, SymmetricProductSpace.mk (s j) = SymmetricProductSpace.mk (t j)) →
        SymmetricProductSpace.mk (glueTuple U e s) = SymmetricProductSpace.mk (glueTuple U e t) := by
    intro s t h
    choose π hπ using fun j => (mk_eq_mk_iff (s j) (t j)).1 (h j)
    let τ : Equiv.Perm (Fin d) := (Equiv.sigmaFiberEquiv c).symm.trans
      ((Equiv.sigmaCongrRight fun j => ((e j).symm.trans (π j)).trans (e j)).trans
        (Equiv.sigmaFiberEquiv c))
    refine (mk_eq_mk_iff _ _).2 ⟨τ, funext fun k => ?_⟩
    show glueTuple U e t k = glueTuple U e s (τ k)
    rw [show τ k = (e (c k) (π (c k) ((e (c k)).symm ⟨k, rfl⟩))).1 from rfl, glueTuple_apply,
      Equiv.symm_apply_apply, glueTuple, hπ (c k)]
    rfl
  have hval : ∀ t, SymmetricProductSpace.mk (glueTuple U e (Function.surjInv hq.surjective
      (Pi.map (fun j => SymmetricProductSpace.mk) t))) =
        SymmetricProductSpace.mk (glueTuple U e t) := fun t =>
    hwd _ _ fun j => congrFun (Function.surjInv_eq hq.surjective _) j
  refine ⟨⟨fun z => SymmetricProductSpace.mk (glueTuple U e (Function.surjInv hq.surjective z)),
    hq.continuous_comp_iff.1 ?_⟩, hval⟩
  refine Continuous.congr (f := fun t => SymmetricProductSpace.mk (glueTuple U e t)) ?_
    fun t => (hval t).symm
  exact SymmetricProductSpace.mk.continuous.comp (continuous_pi fun k =>
    continuous_subtype_val.comp ((continuous_apply _).comp (continuous_apply (c k))))

end Glue

/-- A path stays in the component of its start. -/
theorem apply_mem_connectedComponent {x y : S} (γ : Path x y) (t : unitInterval) :
    γ t ∈ connectedComponent x :=
  (isPreconnected_range γ.continuous).subset_connectedComponent ⟨0, γ.source⟩ (mem_range_self t)

/-- An additive invariant of the paths of a component extends by zero to the paths of the
surface. -/
theorem exists_invariant_extend (x₀ : S) {G : Type*} [AddCommGroup G]
    {Θ : ∀ ⦃x y : connectedComponent x₀⦄, Path x y → G} (hΘ : IsPathInvariant Θ) :
    ∃ Θ' : ∀ ⦃x y : S⦄, Path x y → G, IsPathInvariant Θ' ∧
      (∀ {x y : connectedComponent x₀} (γ : Path x y) {x' y' : S} (γ' : Path x' y'),
        (∀ t, γ' t = γ t) → Θ' γ' = Θ γ) ∧
      ∀ {x y : S} (γ : Path x y), x ∉ connectedComponent x₀ → Θ' γ = 0 := by
  classical
  have hmem : ∀ {x y : S}, x ∈ connectedComponent x₀ → ∀ (γ : Path x y) t,
      γ t ∈ connectedComponent x₀ := fun hx γ t =>
    connectedComponent_eq hx ▸ apply_mem_connectedComponent γ t
  have hend : ∀ {x y : S}, x ∈ connectedComponent x₀ → Path x y → y ∈ connectedComponent x₀ :=
    fun hx γ => γ.target ▸ hmem hx γ 1
  let res : ∀ {x y : S} (hx : x ∈ connectedComponent x₀) (γ : Path x y),
      Path (⟨x, hx⟩ : connectedComponent x₀) ⟨y, hend hx γ⟩ := fun hx γ =>
    { toFun := fun t => ⟨γ t, hmem hx γ t⟩
      continuous_toFun := γ.continuous.subtype_mk _
      source' := Subtype.ext γ.source
      target' := Subtype.ext γ.target }
  refine ⟨fun x y γ => if hx : x ∈ connectedComponent x₀ then Θ (res hx γ) else 0,
    ⟨fun {x y z} p q => ?_, fun {x y p q} h => ?_⟩, fun {x y} γ {x' y'} γ' h => ?_,
    fun γ hx => dif_neg hx⟩
  · by_cases hx : x ∈ connectedComponent x₀
    · have hy := hend hx p
      simp only [dif_pos hx, dif_pos hy, ← hΘ.trans]
      refine IsPathInvariant.congr Θ _ _ fun t => Subtype.ext ?_
      show (p.trans q) t = ((res hx p).trans (res hy q) t).1
      simp only [Path.trans_apply]
      split_ifs <;> rfl
    · have hy : y ∉ connectedComponent x₀ := fun hy => hx (hend hy p.symm)
      simp only [dif_neg hx, dif_neg hy, add_zero]
  · by_cases hx : x ∈ connectedComponent x₀
    · simp only [dif_pos hx]
      obtain ⟨H⟩ := h
      have hH : ∀ z, H z ∈ connectedComponent x₀ := fun z =>
        connectedComponent_eq hx ▸ (isPreconnected_range H.continuous).subset_connectedComponent
          ⟨(0, 0), by simp⟩ (mem_range_self z)
      exact hΘ.homotopic ⟨{
        toFun := fun z => ⟨H z, hH z⟩
        continuous_toFun := H.continuous.subtype_mk _
        map_zero_left := fun t => Subtype.ext (H.map_zero_left t)
        map_one_left := fun t => Subtype.ext (H.map_one_left t)
        prop' := fun s t ht => Subtype.ext (H.prop' s t ht) }⟩
    · simp only [dif_neg hx]
  · have hx : x' ∈ connectedComponent x₀ := by
      rw [← γ'.source, h]
      exact (γ 0).2
    simp only [dif_pos hx]
    exact IsPathInvariant.congr Θ _ _ fun t => Subtype.ext (h t)

variable [ChartedSpace ℂ S] [RiemannSurface S]

/-- **Two tuples of paths spread over the components have homotopic images** when every entry
shares its component with another, the ends agree up to order, and every additive homotopy
invariant of paths has the same sum on both. -/
theorem homotopic_of_paired {p q p' q' : Fin d → S} (P : ∀ k, Path (p k) (q k))
    (Q : ∀ k, Path (p' k) (q' k)) (hpair : ∀ k, ∃ l ≠ k, p l ∈ connectedComponent (p k))
    (hp : SymmetricProductSpace.mk p = SymmetricProductSpace.mk p')
    (hq : SymmetricProductSpace.mk q = SymmetricProductSpace.mk q')
    (h : ∀ (G : Type u) [AddCommGroup G] (Θ : ∀ ⦃x y : S⦄, Path x y → G), IsPathInvariant Θ →
      ∑ k, Θ (P k) = ∑ k, Θ (Q k)) :
    (tuplePath P).Homotopic ((tuplePath Q).cast hp hq) := by
  classical
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  obtain ⟨σ, hσ⟩ := (mk_eq_mk_iff p p').1 hp
  obtain ⟨ν, hν⟩ := (mk_eq_mk_iff q q').1 hq
  let c₀ : Fin d → Set S := fun k => connectedComponent (p k)
  let c : Fin d → range c₀ := fun k => ⟨c₀ k, mem_range_self k⟩
  have hfp : ∀ k, p' k = p (σ k) := fun k => congrFun hσ k
  have hfq : ∀ k, q' k = q (ν k) := fun k => congrFun hν k
  have hin : ∀ k t, P k t ∈ (c k : Set S) := fun k t => apply_mem_connectedComponent (P k) t
  have hin' : ∀ k t, Q k t ∈ (c (σ k) : Set S) := fun k t =>
    show Q k t ∈ connectedComponent (p (σ k)) from hfp k ▸ apply_mem_connectedComponent (Q k) t
  have hblock : ∀ (j : range c₀) x, x ∈ j.1 → connectedComponent x = j.1 := by
    rintro ⟨-, k, rfl⟩ x hx
    exact (connectedComponent_eq hx).symm
  have hsame : ∀ k, c (σ k) = c (ν k) := fun k => Subtype.ext <| by
    have h1 : q (ν k) ∈ (c (σ k)).1 := by rw [← hfq k, ← (Q k).target]; exact hin' k 1
    have h2 : q (ν k) ∈ (c (ν k)).1 := by
      have := hin (ν k) 1
      rwa [(P (ν k)).target] at this
    rw [← hblock _ _ h1, ← hblock _ _ h2]
  -- the places of each block
  let n : range c₀ → ℕ := fun j => Fintype.card {k // c k = j}
  let e : ∀ j, Fin (n j) ≃ {k // c k = j} := fun j => (Fintype.equivFin _).symm
  let e' : ∀ j, Fin (n j) ≃ {k // c (σ k) = j} := fun j =>
    (e j).trans (σ.subtypeEquiv fun _ => Iff.rfl).symm
  have hn : ∀ j, 2 ≤ n j := by
    rintro ⟨-, k, rfl⟩
    obtain ⟨l, hl, hmem⟩ := hpair k
    exact Fintype.one_lt_card_iff.2
      ⟨⟨k, rfl⟩, ⟨l, Subtype.ext (connectedComponent_eq hmem).symm⟩,
        fun h => hl (congrArg Subtype.val h).symm⟩
  -- one homotopy for each block
  have hopen : ∀ j : range c₀, IsOpen j.1 := by
    rintro ⟨-, k, rfl⟩
    exact isOpen_connectedComponent
  let U : range c₀ → TopologicalSpace.Opens S := fun j => ⟨j.1, hopen j⟩
  let p₁ : ∀ j, Fin (n j) → U j := fun j i =>
    ⟨P (e j i).1 0, (e j i).2.subst (motive := fun z => P (e j i).1 0 ∈ (z : range c₀).1) (hin _ 0)⟩
  let q₁ : ∀ j, Fin (n j) → U j := fun j i =>
    ⟨P (e j i).1 1, (e j i).2.subst (motive := fun z => P (e j i).1 1 ∈ (z : range c₀).1) (hin _ 1)⟩
  let p₂ : ∀ j, Fin (n j) → U j := fun j i =>
    ⟨Q (e' j i).1 0,
      (e' j i).2.subst (motive := fun z => Q (e' j i).1 0 ∈ (z : range c₀).1) (hin' _ 0)⟩
  let q₂ : ∀ j, Fin (n j) → U j := fun j i =>
    ⟨Q (e' j i).1 1,
      (e' j i).2.subst (motive := fun z => Q (e' j i).1 1 ∈ (z : range c₀).1) (hin' _ 1)⟩
  let P₁ : ∀ j i, Path (p₁ j i) (q₁ j i) := fun j i =>
    { toFun := fun t => ⟨P (e j i).1 t,
        (e j i).2.subst (motive := fun z => P (e j i).1 t ∈ (z : range c₀).1) (hin _ t)⟩
      continuous_toFun := (P _).continuous.subtype_mk _
      source' := rfl
      target' := rfl }
  let P₂ : ∀ j i, Path (p₂ j i) (q₂ j i) := fun j i =>
    { toFun := fun t => ⟨Q (e' j i).1 t,
        (e' j i).2.subst (motive := fun z => Q (e' j i).1 t ∈ (z : range c₀).1) (hin' _ t)⟩
      continuous_toFun := (Q _).continuous.subtype_mk _
      source' := rfl
      target' := rfl }
  have h₁ : ∀ j, SymmetricProductSpace.mk (p₁ j) = SymmetricProductSpace.mk (p₂ j) := by
    refine fun j => congrArg _ (funext fun i => Subtype.ext ?_)
    show P (e j i).1 0 = Q (e' j i).1 0
    rw [(P _).source, (Q _).source, hfp]
    exact congrArg p (σ.apply_symm_apply _).symm
  have h₂ : ∀ j, SymmetricProductSpace.mk (q₁ j) = SymmetricProductSpace.mk (q₂ j) := by
    intro j
    let π : Equiv.Perm (Fin (n j)) := (e' j).trans
      ((ν.subtypeEquiv (q := fun k => c k = j) fun k => by rw [hsame k]).trans (e j).symm)
    refine (mk_eq_mk_iff _ _).2 ⟨π, funext fun i => Subtype.ext ?_⟩
    show Q (e' j i).1 1 = P (e j (π i)).1 1
    rw [(P _).target, (Q _).target, hfq]
    exact congrArg q (by simp [π])
  have hhom : ∀ j, (tuplePath (P₁ j)).Homotopic ((tuplePath (P₂ j)).cast (h₁ j) (h₂ j)) := by
    intro j
    obtain ⟨k₀, hk₀⟩ := j.2
    have : Nonempty (U j) :=
      ⟨⟨p k₀, show p k₀ ∈ j.1 by rw [← hk₀]; exact mem_connectedComponent⟩⟩
    have : ConnectedSpace (U j) :=
      Subtype.connectedSpace (show IsConnected j.1 by
        rw [← hk₀]
        exact isConnected_connectedComponent)
    have : LocallyPathConnectedSpace S := ChartedSpace.locallyPathConnectedSpace ℂ S
    have : LocallyPathConnectedSpace (U j) := (U j).2.locallyPathConnectedSpace
    have : PathConnectedSpace (U j) := pathConnectedSpace_iff_connectedSpace.2 inferInstance
    refine homotopic_of_forall_additive (hn j) (P₁ j) (P₂ j) (h₁ j) (h₂ j)
      fun G _ Θ hadd hinv => ?_
    obtain ⟨x₀, hx₀⟩ : ∃ x₀, j.1 = connectedComponent x₀ := ⟨_, hk₀.symm⟩
    let ι : C(connectedComponent x₀, U j) := ⟨fun z => ⟨z.1, hx₀.symm.subset z.2⟩, by fun_prop⟩
    let Θ₀ : ∀ ⦃x y : connectedComponent x₀⦄, Path x y → G := fun x y γ =>
      Θ _ _ (γ.map ι.continuous)
    have hΘ₀ : IsPathInvariant Θ₀ :=
      ⟨fun γ δ => by simp only [Θ₀, Path.map_trans]; exact hadd _ _ _ _ _,
        fun hγ => hinv _ _ _ _ (hγ.map ι)⟩
    obtain ⟨Θ', hΘ', hval, hzero⟩ := exists_invariant_extend x₀ hΘ₀
    have hterm : ∀ {x y : U j} (γ : Path x y) {x' y' : S} (γ' : Path x' y'),
        (∀ t, γ' t = γ t) → Θ' γ' = Θ x y γ := fun {x y} γ {x' y'} γ' hγ => by
      let γ₀ : Path (⟨x.1, hx₀.subset x.2⟩ : connectedComponent x₀) ⟨y.1, hx₀.subset y.2⟩ :=
        γ.map (f := fun z : U j => (⟨z.1, hx₀.subset z.2⟩ : connectedComponent x₀)) (by fun_prop)
      rw [hval γ₀ γ' hγ]
      exact IsPathInvariant.congr (fun a b g => Θ a b g) _ _ fun t => rfl
    have key : ∀ {r r' : Fin d → S} (R : ∀ k, Path (r k) (r' k)) (c' : Fin d → range c₀)
        (f : Fin (n j) ≃ {k // c' k = j}), (∀ k, r k ∈ (c' k).1) →
        ∑ k, Θ' (R k) = ∑ i, Θ' (R (f i).1) := by
      intro r r' R c' f hr
      rw [Fintype.sum_equiv f (fun i => Θ' (R (f i).1)) (fun w => Θ' (R w.1)) fun _ => rfl,
        ← Finset.sum_subtype (Finset.univ.filter fun k => c' k = j) (fun k => by simp)
          fun k => Θ' (R k)]
      refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk => hzero _ fun hx => ?_).symm
      refine hk (Finset.mem_filter.2 ⟨Finset.mem_univ k, Subtype.ext ?_⟩)
      rw [← hblock _ _ (hr k), ← connectedComponent_eq hx, hx₀]
    have hsum := h G Θ' hΘ'
    rw [key P c (e j) fun k => mem_connectedComponent,
      key Q (c ∘ σ) (e' j) fun k => (Q k).source ▸ hin' k 0] at hsum
    simpa only [hterm (P₁ j _) (P _) fun _ => rfl, hterm (P₂ j _) (Q _) fun _ => rfl] using hsum
  -- the blocks together
  obtain ⟨G, hG⟩ := exists_glue (fun j => (U j : Set S)) e
  have hPG : ∀ t, G (fun j => tuplePath (P₁ j) t) = tuplePath P t := fun t =>
    (hG fun j i => P₁ j i t).trans (congrArg _ (funext fun k =>
      congrArg (fun w : {l // c l = c k} => P w.1 t) ((e (c k)).apply_symm_apply ⟨k, rfl⟩)))
  have hQG : ∀ t, G (fun j => tuplePath (P₂ j) t) = tuplePath Q t := fun t => by
    refine (hG fun j i => P₂ j i t).trans ?_
    refine (mk_eq_mk_iff _ _).2 ⟨σ, funext fun k => ?_⟩
    show Q k t = glueTuple _ e _ (σ k)
    refine ((congrArg (fun w : {l // c l = c (σ k)} => Q (σ.symm w.1) t)
      ((e (c (σ k))).apply_symm_apply ⟨σ k, rfl⟩)).trans ?_).symm
    exact congrArg (fun l => Q l t) (σ.symm_apply_apply k)
  obtain ⟨H⟩ : (Path.pi fun j => tuplePath (P₁ j)).Homotopic
      (Path.pi fun j => (tuplePath (P₂ j)).cast (h₁ j) (h₂ j)) :=
    ⟨Path.Homotopic.piHomotopy _ _ fun j => (hhom j).some⟩
  have hends : ∀ {x y x' y' : SymmetricProductSpace S d} {γ δ : Path x y} (e₁ : x = x')
      (e₂ : y = y') {γ' δ' : Path x' y'}, (∀ t, γ t = γ' t) → (∀ t, δ t = δ' t) →
      γ.Homotopic δ → γ'.Homotopic δ' := by
    intro x y x' y' γ δ e₁ e₂
    subst e₁ e₂
    intro γ' δ' hγ hδ hh
    obtain rfl : γ = γ' := Path.ext (funext hγ)
    obtain rfl : δ = δ' := Path.ext (funext hδ)
    exact hh
  exact hends (by rw [← (tuplePath P).source, ← hPG 0]; simp)
    (by rw [← (tuplePath P).target, ← hPG 1]; simp) hPG hQG (Path.Homotopic.map ⟨H⟩ G)

end FloerAnalysis.PathHomotopy
