/-
The values of all tangles over a face are combinations of those with given numbers of arcs and
tripods.
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.LayersFace
import Canon.Lemmas.FurtherTheorems.SLnInjective.LayersFork
import Canon.Lemmas.FurtherTheorems.SLnInjective.LayersPaths
import Canon.Lemmas.FurtherTheorems.SLnInjective.LayersPlanar
import Canon.Lemmas.FurtherTheorems.SLnInjective.LayersRead
import Canon.Lemmas.FurtherTheorems.SLnInjective.LayersSquare

/-!
# Tangles over a face with sorted sides

Let every side of a face have ends of one direction followed by ends of the other, and let the
values of the tangles over the face satisfy the relations for trivalent vertices. For all numbers of
arcs between different sides and of tripods there is one tangle, and the values of these tangles
span the values of all tangles.

## Main definitions

* `FurtherTheorems.SLnInjective.standardTangle`: the tangle of given numbers of arcs and tripods.

## Main results

* `FurtherTheorems.SLnInjective.IsFaceFunctional.mem_span_standardTangle`: their values span.
-/

open CategoryTheory TangleB Skein.A2Layers

universe u w

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {m s t : List Bool}

namespace WebFunctor

section

variable {R : Type*} [CommRing R] {p : Rˣ} {A : Type*} [Category A] [Preadditive A] [Linear R A]
  (F : WebFunctor p A)

/-- A circle is a number. -/
theorem loop_run (u v : List Bool) (x : Bool) :
    F.run (shift u.length (loopWeb x)) (u ++ v) (u ++ v) =
      (((p ^ 6 : Rˣ) : R) + 1 + (((p ^ 6)⁻¹ : Rˣ) : R)) • 𝟙 (F.obj (u ++ v)) := by
  have h : u ++ v = u ++ [] ++ v := by simp
  refine (F.cons_eq_run (.cup x) (a := u) (b := v) [(u.length + 0, .cap x)] rfl rfl h).trans ?_
  refine (congrArg (· ≫ _) (F.single_run (.cap x) (a := u) (b := v) rfl h rfl)).trans ?_
  refine (F.map_comp _ _).symm.trans ((congrArg F.map (put_comp ..)).trans ?_)
  exact F.circle x h

/-- A row of new vertices is a combination of layered webs. -/
theorem row_mem_span_run (r : List Bool) (h : t = s ++ fans 3 r) : F.row r s t h ∈
    Submodule.span R ((fun l => F.run l t s) '' {l | exec t l = some s}) := by
  induction r generalizing s with
  | nil => exact F.map_mem_span_run _
  | cons x r ih => exact F.comp_mem_span_run (F.create_mem_span_run x rfl) (ih _)

/-- The values of all morphisms between a word and the empty word are combinations of the values of
the grown webs of paths without loose pairs away from `C`, if caps and forks vanish there. -/
theorem apply_mem_span_tight {Q : Type*} [AddCommGroup Q] [Module R Q] {w : List Bool}
    (E : (F.obj w ⟶ F.obj []) →ₗ[R] Q) (C : Set ℕ)
    (hcup : ∀ (u v : List Bool) (x : Bool) (hw : w = u ++ [x, !x] ++ v), u.length + 1 ∉ C →
      ∀ g, E (F.map (put (capOf x) u v hw (rfl : u ++ [] ++ v = _)) ≫ g) = 0)
    (hfork : ∀ (u v : List Bool) (x : Bool), w = u ++ [x, x] ++ v → u.length + 1 ∉ C →
      ∀ g, E (F.run (fork u.length x) (u ++ [!x] ++ v) w ≫ g) = 0)
    (r : List Bool) (f : FT.of (w ++ fans 3 r) ⟶ FT.of []) :
    E (F.row r w _ rfl ≫ F.map f) ∈ Submodule.span R ((fun π => E (F.run (grownWeb π) [] w)) ''
      {π | letters π = w ∧ Fits 0 π 0 ∧
        ∀ u v e f, π = u ++ [e, f] ++ v → u.length + 1 ∉ C → ¬ IsLoose e f}) := by
  refine Submodule.mem_comap (f := E).1 (Submodule.span_le.2 ?_
    (F.comp_mem_span_run (F.row_mem_span_run r rfl) (F.map_mem_span_run f)))
  rintro _ ⟨l, hl, rfl⟩
  refine mem_span_tight (fun l => E (F.run l [] w)) C (fun l l' hl h => ?_)
    (fun q q' u v x hq hq' => ?_) (fun q q' u v d B hB hq hq' => ?_) (fun l u v x hl h hC => ?_)
    (fun l u v x hl h hC => ?_) l hl
  · rw [F.iso_run h hl]
    exact Submodule.mem_span_singleton_self _
  · have h : exec [] (q ++ shift u.length (loopWeb x)) = some (u ++ v) := by
      have h := exec_shift (exec_loopWeb x) u v
      rw [List.append_nil] at h
      rw [exec_append, hq]
      exact h
    have h' : F.run (q ++ shift u.length (loopWeb x)) [] (u ++ v) =
        (((p ^ 6 : Rˣ) : R) + 1 + (((p ^ 6)⁻¹ : Rˣ) : R)) • F.run q [] (u ++ v) := by
      rw [F.append_run hq, F.loop_run, Linear.smul_comp, Category.id_comp]
    rw [F.append_run h, h', F.append_run hq, Linear.comp_smul, map_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · have h : exec [] (q ++ shift u.length B) = some (u ++ d ++ v) := by
      rw [exec_append, hq]
      exact exec_shift hB.exec_eq u v
    rw [F.append_run h, F.append_run hq]
    let E' : (F.obj (u ++ d ++ v) ⟶ F.obj (u ++ d ++ v)) →ₗ[R] Q :=
      E ∘ₗ Linear.leftComp R _ (F.run q' (u ++ d ++ v) w) ∘ₗ
        Linear.rightComp R _ (F.run q [] (u ++ d ++ v))
    refine Submodule.mem_comap (f := E').1 (Submodule.span_le.2 ?_ (F.bad_run u v hB rfl))
    rintro _ ⟨k, ⟨hk, hk'⟩, rfl⟩
    have h' : exec [] (q ++ k) = some (u ++ d ++ v) := by rw [exec_append, hq]; exact hk
    refine Submodule.subset_span ⟨q ++ k ++ q', ⟨?_, by simpa using hk'⟩, congrArg E ?_⟩
    · rw [exec_append, h']
      exact hq'
    · rw [F.append_run h', F.append_run hq]
      rfl
  · have hm : exec [] l = some (u ++ [] ++ v) := by simpa using hl
    rw [F.append_run hm, F.cup_run x u v h.symm rfl]
    exact hcup u v x h.symm hC _
  · rw [F.append_run hl]
    exact hfork u v x h.symm hC _

end

end WebFunctor

section

variable {c : Fin 3 → List Bool} {a b : Fin 3 → ℕ}

/-- The word at the sides of a face with sorted sides. -/
theorem portWord_eq_triangleWord
    (hc : ∀ i, c i = List.replicate (a i) true ++ List.replicate (b i) false) :
    portWord c = triangleWord (fun _ => true) b a := by
  simp [portWord, triangleWord, sideWord, hc]

/-- Two neighbouring places away from the corners belong to one side. -/
theorem isInSide_of_notMem_corners
    (hc : ∀ i, c i = List.replicate (a i) true ++ List.replicate (b i) false) {u d v : List Bool}
    (h : portWord c = u ++ d ++ v) (hd : d.length = 2) (hu : u.length + 1 ∉ corners b a) :
    IsInSide c u d := by
  have hl : ∀ i, (c i).length = a i + b i := fun i => by simp [hc]
  have h' := congrArg List.length h
  simp only [portWord, List.length_map, List.length_append, List.length_reverse, hl, hd] at h'
  simp only [corners, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hu
  have e₀ : Finset.Iio (0 : Fin 3) = ∅ := rfl
  have e₁ : Finset.Iio (1 : Fin 3) = {0} := rfl
  have e₂ : Finset.Iio (2 : Fin 3) = {0, 1} := rfl
  have e₃ : Finset.Iic (0 : Fin 3) = {0} := rfl
  have e₄ : Finset.Iic (1 : Fin 3) = {0, 1} := rfl
  have e₅ : Finset.Iic (2 : Fin 3) = {0, 1, 2} := rfl
  rcases Nat.lt_or_ge (u.length + 1) (b 0 + a 0) with h₀ | h₀
  · exact ⟨0, by simp [e₀], by simp [e₃, hl, hd]; omega⟩
  · rcases Nat.lt_or_ge (u.length + 1) (b 0 + a 0 + (b 1 + a 1)) with h₁ | h₁
    · exact ⟨1, by simp [e₁, hl]; omega, by simp [e₄, hl, hd]; omega⟩
    · exact ⟨2, by simp [e₂, hl]; omega, by simp [e₅, hl, hd]; omega⟩

/-- The tangle over a face with sorted sides that has given numbers of arcs and tripods. -/
def standardTangle (hc : ∀ i, c i = List.replicate (a i) true ++ List.replicate (b i) false)
    (d : PieceCount b a) : FaceTangle 3 (portWord c) :=
  ⟨_, webTangle (grownWeb (piecePath (fun _ => true) d)) [] (portWord c) (by
    rw [(grow_grownWeb (fits_piecePath _ d)).exec_eq, letters_piecePath,
      portWord_eq_triangleWord hc])⟩

variable {R : Type u} {Q : Type w} [CommRing R] [AddCommGroup Q] [Module R Q] {p : Rˣ}
  {L : FaceTangle 3 (portWord c) → Q}

/-- A cap in one side vanishes. -/
theorem map_capOf_eq_zero (hL : IsFaceFunctional p c L)
    {F : WebFunctor p (ModuleCat.{w} R)} {φ : F.obj (portWord c)} {e : F.obj [] →ₗ[R] Q}
    (h₁ : ∀ r f, e ((F.row r _ _ rfl ≫ F.map f).hom φ) = L ⟨r, f⟩)
    (h₂ : ∀ (t : List Bool) (ψ : F.obj t), (∀ r (f : FT.of (t ++ fans 3 r) ⟶ FT.of []),
      e ((F.row r _ _ rfl ≫ F.map f).hom ψ) = 0) → ψ = 0) {u v : List Bool} {x : Bool}
    (hw : portWord c = u ++ [x, !x] ++ v) (ht : t = u ++ [] ++ v) (hs : IsInSide c u [x, !x]) :
    (F.map (put (capOf x) u v hw ht)).hom φ = 0 := by
  refine h₂ _ _ fun r f => ?_
  have h := F.map_comp_row (put (capOf x) u v hw ht) r rfl rfl
  rw [put_put] at h
  have h₃ : L ⟨r, put (capOf x) u (v ++ fans 3 r) (by simp [hw]) (by simp) ≫
      eqToHom (congrArg FT.of (by simp [ht] : u ++ (v ++ fans 3 r) = t ++ fans 3 r)) ≫ f⟩ = 0 :=
    hL.cap r u v x _ hs _
  rw [← Category.assoc, put_comp_eqToHom, ← h₁, F.map_comp, ← Category.assoc] at h₃
  exact (congrArg (fun g => e ((g ≫ F.map f).hom φ)) h).trans h₃

/-- A fork in one side vanishes. -/
theorem fork_eq_zero (hL : IsFaceFunctional p c L)
    {F : WebFunctor p (ModuleCat.{w} R)} {φ : F.obj (portWord c)} {e : F.obj [] →ₗ[R] Q}
    (h₁ : ∀ r f, e ((F.row r _ _ rfl ≫ F.map f).hom φ) = L ⟨r, f⟩)
    (h₂ : ∀ (t : List Bool) (ψ : F.obj t), (∀ r (f : FT.of (t ++ fans 3 r) ⟶ FT.of []),
      e ((F.row r _ _ rfl ≫ F.map f).hom ψ) = 0) → ψ = 0) {u v : List Bool} {x : Bool}
    (hw : portWord c = u ++ [x, x] ++ v) (ht : t = u ++ [!x] ++ v) (hs : IsInSide c u [x, x]) :
    (F.run (fork u.length x) t (portWord c)).hom φ = 0 := by
  obtain ⟨m, hm⟩ : ∃ m, m = u ++ [x, x] ++ ([!x, !x, !x] ++ v) ++ [] := ⟨_, rfl⟩
  refine h₂ _ _ fun r f => ?_
  rw [F.fork_run u v x hw ht (by simp [hw]) hm (by simp [hm]) (by simp [ht])]
  have h := F.map_comp_row (t := portWord c ++ fans 3 ((!x) :: r))
    (put (back [!x, !x, !x] v) (u ++ [x, x]) [] (s := portWord c ++ [!x, !x, !x]) (by simp [hw])
        hm ≫ put (twoCaps x) u ([!x] ++ v) (by simp [hm]) (by simp [ht] : t = _)) r
    (by simp [fans]) rfl
  have h₃ : L ⟨(!x) :: r, put (back [!x, !x, !x] v) (u ++ [x, x]) (fans 3 r)
      (by simp [hw, fans]) rfl ≫ put (twoCaps x) u ([!x] ++ (v ++ fans 3 r)) (by simp) (by simp) ≫
        eqToHom (congrArg FT.of (by simp [ht] : u ++ ([!x] ++ (v ++ fans 3 r)) = t ++ fans 3 r)) ≫
          f⟩ = 0 := hL.fork r u v x 1 rfl _ hs _
  have h₄ : put (put (back [!x, !x, !x] v) (u ++ [x, x]) [] (s := portWord c ++ [!x, !x, !x])
        (by simp [hw]) hm ≫ put (twoCaps x) u ([!x] ++ v) (by simp [hm]) (by simp [ht] : t = _))
          [] (fans 3 r) (by simp [fans] : portWord c ++ fans 3 ((!x) :: r) = _) rfl ≫ f =
      put (back [!x, !x, !x] v) (u ++ [x, x]) (fans 3 r) (by simp [hw, fans]) rfl ≫
        put (twoCaps x) u ([!x] ++ (v ++ fans 3 r)) (by simp) (by simp) ≫ eqToHom (congrArg FT.of
          (by simp [ht] : u ++ ([!x] ++ (v ++ fans 3 r)) = t ++ fans 3 r)) ≫ f := by
    rw [← Category.assoc (put (twoCaps x) _ _ _ _), put_comp_eqToHom, put_comp', put_put, put_put,
      ← Category.assoc]
    refine congrArg (· ≫ f) (comp_eq_comp _ _ _ _ (by simp [hm]) ?_ ?_)
    · exact heq_put_put _ _ _ _ _ rfl rfl
    · exact heq_put_put _ _ _ _ _ rfl (by simp)
  rw [← h₄, ← h₁, F.map_comp, ← Category.assoc] at h₃
  refine (congrArg (fun g => e ((F.create (!x) rfl ≫ g ≫ F.map f).hom φ)) h).trans ?_
  exact h₃

/-- **Tangles over one face.** The value of every tangle over a face with sorted sides is a
combination of the values of the tangles with given numbers of arcs and tripods. -/
theorem IsFaceFunctional.mem_span_standardTangle (hL : IsFaceFunctional p c L)
    (hc : ∀ i, c i = List.replicate (a i) true ++ List.replicate (b i) false)
    (T : FaceTangle 3 (portWord c)) :
    L T ∈ Submodule.span R (Set.range fun d : PieceCount b a => L (standardTangle hc d)) := by
  obtain ⟨F, φ, e, h₁, h₂⟩ := hL.exists_webFunctor
  let E : (F.obj (portWord c) ⟶ F.obj []) →ₗ[R] Q :=
    { toFun := fun f => e (f.hom φ)
      map_add' := fun f g => by rw [ModuleCat.hom_add, LinearMap.add_apply, map_add]
      map_smul' := fun r f => by rw [ModuleCat.hom_smul, LinearMap.smul_apply, map_smul]; rfl }
  obtain ⟨r, f⟩ := T
  rw [← h₁]
  refine Submodule.span_le.2 ?_ (F.apply_mem_span_tight E (corners b a) (fun u v x hw hC g => ?_)
    (fun u v x hw hC g => ?_) r f)
  · rintro _ ⟨π, ⟨hπ, hf, hT⟩, rfl⟩
    obtain ⟨d, rfl⟩ := exists_piecePath_eq (hπ.trans (portWord_eq_triangleWord hc)) hf hT
    refine Submodule.subset_span ⟨d, (h₁ _ _).symm.trans ?_⟩
    exact congrArg E (F.row_comp_map_eq_run _).symm
  · have h := map_capOf_eq_zero hL h₁ h₂ hw rfl (isInSide_of_notMem_corners hc hw rfl hC)
    exact (congrArg (fun ψ => e (g.hom ψ)) h).trans (by rw [map_zero, map_zero])
  · have h := fork_eq_zero hL h₁ h₂ hw rfl (isInSide_of_notMem_corners hc hw rfl hC)
    exact (congrArg (fun ψ => e (g.hom ψ)) h).trans (by rw [map_zero, map_zero])

end

end FurtherTheorems.SLnInjective
